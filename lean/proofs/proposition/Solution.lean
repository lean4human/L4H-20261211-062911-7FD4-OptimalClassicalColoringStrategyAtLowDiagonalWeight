-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Information.ColoringGames.BolducJenningsClassicalValue

open Finset
open scoped BigOperators
open D5.S3.Quantum.Information.ColoringGames.BolducJenningsClassicalValue

-- These counting and score identities use the proofs in the fixed upstream file.
private def balanced (d s : ℕ) (i : Fin d) : ℕ :=
  s / d + if (i : ℕ) < s % d then 1 else 0

private theorem balanced_totals (d s : ℕ) (h : 0 < d ∨ s = 0) :
    (∑ i, balanced d s i) = s ∧ (∑ i, balanced d s i ^ 2) = B d s := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hs : s = 0 := h.resolve_left (by omega)
    subst s
    simp [B]
  have hr : s % d < d := Nat.mod_lt _ (Nat.pos_of_ne_zero hd)
  have hc : (∑ i : Fin d, if (i : ℕ) < s % d then (1 : ℕ) else 0) = s % d := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, Nat.min_eq_right hr.le]
  constructor
  · simp only [balanced, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      hc]
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  · have hterm (i : Fin d) :
        balanced d s i ^ 2 =
          (s / d) ^ 2 + (2 * (s / d) + 1) * (if (i : ℕ) < s % d then 1 else 0) := by
      simp only [balanced]
      split <;> ring
    simp only [hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, hc, B, Nat.cast_id]

private def count {n m : ℕ} (f : Fin n → Fin m) (i : Fin m) : ℕ :=
  (univ.filter fun x => f x = i).card

private def agreements {n m : ℕ} (σ : Strategy n m) : ℕ :=
  (univ.filter fun x => σ.1 x = σ.2 x).card

private def collisions {n m : ℕ} (σ : Strategy n m) : ℕ :=
  (univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).card

private theorem collisions_eq {n m : ℕ} (σ : Strategy n m) :
    collisions σ = ∑ i, count σ.1 i * count σ.2 i := by
  let s := univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2
  have h := card_eq_sum_card_fiberwise (s := s) (t := univ) (f := fun xy => σ.1 xy.1)
    (fun _ _ => mem_univ _)
  change s.card = _
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [count, count, ← card_product]
  congr 1
  ext xy
  simp only [s, mem_filter, mem_univ, true_and, mem_product]
  exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩

private theorem diagonal_count {n : ℕ} (F : Fin n → Prop) [DecidablePred F] :
    (univ.filter fun xy : Fin n × Fin n => xy.1 = xy.2 ∧ F xy.1).card =
      (univ.filter F).card := by
  rw [← filter_filter, ← univ_product_univ, ← diag_eq_filter, diag, filter_map, card_map]
  rfl

private theorem diagonal_agreements {n m : ℕ} (σ : Strategy n m) :
    (univ.filter fun xy : Fin n × Fin n => xy.1 = xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card =
      agreements σ := by
  have h : (univ.filter fun xy : Fin n × Fin n => xy.1 = xy.2 ∧ σ.1 xy.1 = σ.2 xy.2) =
      univ.filter (fun xy => xy.1 = xy.2 ∧ σ.1 xy.1 = σ.2 xy.1) := by
    ext xy
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hD, hK⟩
      exact ⟨hD, hD.symm ▸ hK⟩
    · rintro ⟨hD, hK⟩
      exact ⟨hD, hD ▸ hK⟩
  rw [h]
  exact diagonal_count (fun x => σ.1 x = σ.2 x)

private def offWins {n m : ℕ} (σ : Strategy n m) : ℕ :=
  (univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2).card

private theorem off_count (n : ℕ) :
    (univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2).card = n * (n - 1) := by
  rw [filter_not, ← univ_product_univ, ← diag_eq_filter, product_sdiff_diag,
    offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub, Nat.mul_one]

private theorem offWins_add_collisions {n m : ℕ} (σ : Strategy n m) :
    offWins σ + collisions σ = n * (n - 1) + agreements σ := by
  let D (xy : Fin n × Fin n) := xy.1 = xy.2
  let K (xy : Fin n × Fin n) := σ.1 xy.1 = σ.2 xy.2
  let off := univ.filter fun xy => ¬ D xy
  let col := univ.filter K
  have hcol := card_filter_add_card_filter_not (s := col) D
  have hoff := card_filter_add_card_filter_not (s := off) K
  have hdc : (col.filter D).card = agreements σ := by
    simpa only [col, filter_filter, D, K, and_comm] using diagonal_agreements σ
  have hsame : off.filter K = col.filter (fun xy => ¬ D xy) := by
    ext xy
    simp [off, col, and_comm]
  change offWins σ + col.card = n * (n - 1) + agreements σ
  have hwin : (off.filter fun xy => ¬ K xy).card = offWins σ := by
    simp only [off, filter_filter, offWins, D, K]
  rw [hsame, hwin, off_count n] at hoff
  rw [hdc] at hcol
  omega

private noncomputable def offWeight (n : ℕ) (p : ℝ) : ℝ :=
  (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))

private theorem detWin_eq {n m : ℕ} (hn : 1 < n) (p : ℝ) (hp : p < 1)
    (σ : Strategy n m) :
    detWin p σ = probability n p (detScore (tParam n p) σ) := by
  have hnℝ : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum :
      detWin p σ =
        (agreements σ : ℝ) * (p / (n : ℝ)) + (offWins σ : ℝ) * offWeight n p := by
    unfold detWin
    calc
      _ = ∑ xy : Fin n × Fin n,
        ((if xy.1 = xy.2 ∧ σ.1 xy.1 = σ.2 xy.2 then p / (n : ℝ) else 0) +
         (if xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2 then offWeight n p else 0)) := by
        refine sum_congr rfl fun xy _ => ?_
        by_cases hd : xy.1 = xy.2 <;> by_cases hc : σ.1 xy.1 = σ.2 xy.2 <;>
          simp [inputWeight, offWeight, hd, hc]
      _ = _ := by
        simp only [sum_add_distrib, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero,
          diagonal_agreements, offWins]
  have hcount : (offWins σ : ℝ) + (collisions σ : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) + (agreements σ : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) (offWins_add_collisions σ)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      using h
  have hweight : offWeight n p * ((n : ℝ) * ((n : ℝ) - 1)) = 1 - p := by
    unfold offWeight
    field_simp
  have hdiag : offWeight n p * tParam n p = p / (n : ℝ) := by
    unfold offWeight tParam
    field_simp
  change detWin p σ = 1 - p + offWeight n p *
    ((1 + tParam n p) * (agreements σ : ℝ) - (collisions σ : ℝ))
  rw [hsum, ← hdiag, ← hweight]
  have heq : (offWins σ : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) + (agreements σ : ℝ) - (collisions σ : ℝ) :=
    eq_sub_of_add_eq hcount
  rw [heq]
  ring

private def cyclicTable {s d : ℕ} (hd : 0 < d) (x : Fin s) : Fin d :=
  ⟨x.val % d, Nat.mod_lt _ hd⟩

private theorem mul_step (d : ℕ) {a b : ℕ} (h : a < b) :
    d * a + d ≤ d * b := by
  calc
    d * a + d = d * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ d * b := Nat.mul_le_mul_left d (show a + 1 ≤ b by omega)

private theorem cyclic_count (s : ℕ) {d : ℕ} (hd : 0 < d) (i : Fin d) :
    count (cyclicTable (s := s) hd) i = balanced d s i := by
  have hi : i.val < d := i.isLt
  have hr : s % d < d := Nat.mod_lt s hd
  have hs : s % d + d * (s / d) = s := Nat.mod_add_div s d
  have hlt (k : ℕ) : i.val + d * k < s ↔ k < balanced d s i := by
    by_cases h : i.val < s % d
    · simp only [balanced, if_pos h]
      constructor
      · intro hk
        by_contra hn
        have hm : d * (s / d) + d ≤ d * k := mul_step d (by omega)
        omega
      · intro hk
        have hm : d * k ≤ d * (s / d) := Nat.mul_le_mul_left d (by omega)
        omega
    · simp only [balanced, if_neg h, add_zero]
      constructor
      · intro hk
        by_contra hn
        have hm : d * (s / d) ≤ d * k := Nat.mul_le_mul_left d (by omega)
        omega
      · intro hk
        have hm := mul_step d hk
        omega
  have hparts (k : ℕ) :
      (i.val + d * k) / d = k ∧ (i.val + d * k) % d = i.val := by
    generalize hu : i.val + d * k = u
    have hrem : u % d < d := Nat.mod_lt u hd
    have hdiv : u % d + d * (u / d) = u := Nat.mod_add_div u d
    have hquot : u / d = k := by
      rcases lt_trichotomy (u / d) k with h | h | h
      · have hm := mul_step d h
        omega
      · exact h
      · have hm := mul_step d h
        omega
    refine ⟨hquot, ?_⟩
    rw [hquot] at hdiv
    omega
  have hinput (x : {x : Fin s // x.val % d = i.val}) :
      i.val + d * (x.val.val / d) = x.val.val :=
    (congrArg (fun r : ℕ => r + d * (x.val.val / d)) x.property.symm).trans
      (Nat.mod_add_div x.val.val d)
  -- The inputs of color i are indexed by their quotients on division by d.
  let e : {x : Fin s // x.val % d = i.val} ≃ Fin (balanced d s i) :=
    { toFun := fun x =>
        ⟨x.val.val / d, (hlt _).mp (calc
          i.val + d * (x.val.val / d) = x.val.val := hinput x
          _ < s := x.val.isLt)⟩
      invFun := fun k => ⟨⟨i.val + d * k.val, (hlt _).mpr k.isLt⟩, (hparts k.val).2⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Fin.ext
        exact hinput x
      right_inv := fun k => Fin.ext (hparts k.val).1 }
  calc
    count (cyclicTable (s := s) hd) i = Fintype.card {x : Fin s // x.val % d = i.val} := by
      rw [Fintype.card_subtype]
      unfold count
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    _ = balanced d s i := by simpa only [Fintype.card_fin] using Fintype.card_congr e

private theorem cyclic_squares (s : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ i, count (cyclicTable (s := s) hd) i ^ 2) = B d s := by
  simpa only [cyclic_count s hd] using (balanced_totals d s (Or.inl hd)).2

private theorem sync_score (n m : ℕ) (hm : 0 < m) (t : ℝ) :
    detScore t (cyclicTable (s := n) hm, cyclicTable (s := n) hm) =
      (1 + t) * (n : ℝ) - (B m n : ℝ) := by
  let f := cyclicTable (s := n) hm
  have ha : agreements (f, f) = n := by simp [agreements]
  have hcol : collisions (f, f) = B m n := by
    simpa only [collisions_eq, pow_two] using cyclic_squares n hm
  change (1 + t) * (agreements (f, f) : ℝ) - (collisions (f, f) : ℝ) = _
  rw [ha, hcol]

private def blockTable {n m : ℕ} (hm : 0 < m) (s : ℕ) (fallback : Fin m) (x : Fin n) : Fin m :=
  if x.val < s then ⟨(x.val % (m - 2) + 2) % m, Nat.mod_lt _ hm⟩ else fallback

private def blockPair {n m : ℕ} (hm : 2 ≤ m) (s : ℕ) : Strategy n m :=
  (blockTable (by omega) s ⟨0, by omega⟩, blockTable (by omega) s ⟨1, by omega⟩)

private theorem block_score {n m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ n)
    (hfeasible : 0 < m - 2 ∨ s = 0) (t : ℝ) :
    detScore t (blockPair (n := n) hm s) = (1 + t) * (s : ℝ) - (B (m - 2) s : ℝ) := by
  have hdOfInput (x : ℕ) (hx : x < s) : 0 < m - 2 :=
    hfeasible.resolve_right (by omega)
  let f (x : Fin s) : Fin (m - 2) := ⟨x.val % (m - 2), Nat.mod_lt _ (hdOfInput x.val x.isLt)⟩
  have hf : (∑ i, count f i ^ 2) = B (m - 2) s := by
    by_cases hd : 0 < m - 2
    · exact cyclic_squares s hd
    · have hs0 := hfeasible.resolve_left hd
      have hd0 : m - 2 = 0 := by omega
      calc
        (∑ i, count f i ^ 2) = 0 := by
          refine sum_eq_zero fun i _ => ?_
          have hi := i.isLt
          omega
        _ = B (m - 2) s := by simp [hd0, hs0, B]
  let c₀ : Fin m := ⟨0, by omega⟩
  let c₁ : Fin m := ⟨1, by omega⟩
  let shift (i : Fin (m - 2)) : Fin m := ⟨i.val + 2, by have := i.isLt; omega⟩
  have hshift : Function.Injective shift := by
    intro x y h
    have hh := congrArg Fin.val h
    apply Fin.ext
    change x.val + 2 = y.val + 2 at hh
    omega
  have h₀ (i : Fin (m - 2)) : shift i ≠ c₀ := by
    intro h
    have hh := congrArg Fin.val h
    change i.val + 2 = 0 at hh
    omega
  have h₁ (i : Fin (m - 2)) : shift i ≠ c₁ := by
    intro h
    have hh := congrArg Fin.val h
    change i.val + 2 = 1 at hh
    omega
  have h₀₁ : c₀ ≠ c₁ := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 1 at hh
    omega
  let A (x : Fin n) : Fin m := if h : x.val < s then shift (f ⟨x.val, h⟩) else c₀
  let C (x : Fin n) : Fin m := if h : x.val < s then shift (f ⟨x.val, h⟩) else c₁
  have h₀symm (i : Fin (m - 2)) : c₀ ≠ shift i := (h₀ i).symm
  have hmatch (x y : Fin n) :
      A x = C y ↔ ∃ (hx : x.val < s) (hy : y.val < s), f ⟨x.val, hx⟩ = f ⟨y.val, hy⟩ := by
    by_cases hx : x.val < s <;> by_cases hy : y.val < s <;>
      simp [A, C, hx, hy, h₀symm, h₁, h₀₁, hshift.eq_iff]
  have ha : agreements (A, C) = s := by
    have hfil : (univ.filter fun x : Fin n => A x = C x) =
        univ.filter fun x : Fin n => x.val < s := by
      ext x
      simp [hmatch]
    simp [agreements, hfil, Fin.card_filter_val_lt, Nat.min_eq_right hs]
  have hcol : collisions (A, C) = collisions (f, f) := by
    symm
    unfold collisions
    refine card_nbij (fun xy : Fin s × Fin s => (Fin.castLE hs xy.1, Fin.castLE hs xy.2))
      ?_ ?_ ?_
    · intro xy hxy
      have he := (mem_filter.mp hxy).2
      exact mem_filter.mpr ⟨mem_univ _, (hmatch _ _).mpr ⟨xy.1.isLt, xy.2.isLt, he⟩⟩
    · intro xy _ zw _ h
      exact Prod.ext (Fin.castLE_injective hs (congrArg Prod.fst h))
        (Fin.castLE_injective hs (congrArg Prod.snd h))
    · intro xy hxy
      obtain ⟨hx, hy, hxy'⟩ := (hmatch _ _).mp (mem_filter.mp hxy).2
      refine ⟨(⟨xy.1.val, hx⟩, ⟨xy.2.val, hy⟩), mem_filter.mpr ⟨mem_univ _, hxy'⟩, ?_⟩
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  have hcol' : collisions (f, f) = B (m - 2) s := by
    simpa only [collisions_eq, pow_two] using hf
  have hTable (c : Fin m) (x : Fin n) :
      blockTable (by omega) s c x =
        if hx : x.val < s then shift (f ⟨x.val, hx⟩) else c := by
    by_cases hx : x.val < s
    · simp only [blockTable, if_pos hx, dif_pos hx]
      apply Fin.ext
      change (x.val % (m - 2) + 2) % m = x.val % (m - 2) + 2
      have hmod := Nat.mod_lt x.val (hdOfInput x.val hx)
      exact Nat.mod_eq_of_lt (by omega)
    · simp [blockTable, hx]
  have hA : blockTable (by omega) s c₀ = A := funext (hTable c₀)
  have hC : blockTable (by omega) s c₁ = C := funext (hTable c₁)
  change detScore t (blockTable (by omega) s c₀, blockTable (by omega) s c₁) = _
  rw [hA, hC]
  change (1 + t) * (agreements (A, C) : ℝ) - (collisions (A, C) : ℝ) = _
  rw [ha, hcol, hcol']

theorem wishpool_solution : wishpool_target_prop := by
  intro n m p hm hmn hp hlo
  let t := tParam n p
  let s := commonSize n (m - 2) t
  let syncScore := (1 + t) * (n : ℝ) - (B m n : ℝ)
  let blockScore := (1 + t) * (s : ℝ) - (B (m - 2) s : ℝ)
  have hmPos : 0 < m := by omega
  let sync := (cyclicTable (s := n) hmPos, cyclicTable (s := n) hmPos)
  let block := blockPair (n := n) hm s
  let winner : Strategy n m := if blockScore ≤ syncScore then sync else block
  change ∀ w : Convexity.StdSimplex ℝ (Strategy n m), mixedWin p w ≤ detWin p winner
  have hn : 1 < n := by omega
  have hmReal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp' : p < 1 := hlo.trans_le
    ((div_le_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) + 2)).2 (by linarith))
  have hs : s ≤ n := min_le_left _ _
  have hfeasible : 0 < m - 2 ∨ s = 0 := by
    by_cases hd : 0 < m - 2
    · exact Or.inl hd
    · have hd0 : m - 2 = 0 := by omega
      exact Or.inr (by simp [s, commonSize, hd0])
  have hsync : detScore t sync = syncScore := sync_score n m hmPos t
  have hblock : detScore t block = blockScore := block_score hm hs hfeasible t
  have hwin : detWin p winner = probability n p (max syncScore blockScore) := by
    change detWin p (if blockScore ≤ syncScore then sync else block) = _
    by_cases h : blockScore ≤ syncScore
    · rw [if_pos h, max_eq_left h, detWin_eq hn p hp', show tParam n p = t from rfl, hsync]
    · rw [if_neg h, max_eq_right (lt_of_not_ge h).le, detWin_eq hn p hp',
        show tParam n p = t from rfl, hblock]
  intro w
  rw [hwin]
  exact (result n m p hm hmn hp hlo).1.2 (Set.mem_range_self w)
