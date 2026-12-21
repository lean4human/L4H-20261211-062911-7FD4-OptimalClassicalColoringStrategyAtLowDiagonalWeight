-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Information.ColoringGames.BolducJenningsClassicalValue


open Finset
open scoped BigOperators

def ccMod (n k : ℕ) (hk : 0<k) (x : Fin n) : Fin k :=
  ⟨x.val % k, Nat.mod_lt _ hk⟩

def ccSize (n k : ℕ) (i : Fin k) : ℕ :=
  n/k + if i.val < n%k then 1 else 0

theorem ccDivBound (n k : ℕ) (hk : 0<k) (x : Fin n) :
    x.val/k < ccSize n k (ccMod n k hk x) := by
  have h : x.val/k ≤ n/k := Nat.div_le_div_right (Nat.le_of_lt x.isLt)
  have hx := Nat.mod_add_div x.val k
  have hn := Nat.mod_add_div n k
  unfold ccSize ccMod
  dsimp
  split
  · omega
  · rename_i hr
    by_contra! hbad
    have he : x.val/k = n/k := by omega
    rw [he] at hx
    omega

def ccEquiv (n k : ℕ) (hk : 0<k) : Fin n ≃ Σ i : Fin k, Fin (ccSize n k i) where
  toFun x := ⟨ccMod n k hk x,⟨x.val/k,ccDivBound n k hk x⟩⟩
  invFun y :=
    ⟨y.1.val + k*y.2.val, by
      have h := y.2.isLt
      have hn := Nat.mod_add_div n k
      unfold ccSize at h
      split at h
      · rename_i hr
        have hj : y.2.val ≤ n/k := by omega
        have hmul := Nat.mul_le_mul_left k hj
        omega
      · have hj : y.2.val + 1 ≤ n/k := by omega
        have hmul := Nat.mul_le_mul_left k hj
        rw [Nat.mul_add, Nat.mul_one] at hmul
        have hi := y.1.isLt
        omega⟩
  left_inv x := by
    apply Fin.ext
    exact Nat.mod_add_div x.val k
  right_inv := by
    rintro ⟨i,q⟩
    have hi := i.isLt
    apply Sigma.ext
    · apply Fin.ext
      simp [ccMod, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hi]
    · have hdiv : (i.val + k*q.val)/k = q.val := by
        rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hi]
        simp
      apply (Fin.heq_ext_iff (by congr 1; apply Fin.ext; simp [ccMod, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hi])).mpr
      exact hdiv

theorem ccModFiber (n k : ℕ) (hk : 0<k) (i : Fin k) :
    (univ.filter fun x : Fin n => ccMod n k hk x = i).card = ccSize n k i := by
  let e := ccEquiv n k hk
  let er : {x : Fin n // ccMod n k hk x=i} ≃
      {y : Σ j : Fin k, Fin (ccSize n k j) // y.1=i} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  have h := Fintype.card_congr (er.trans (Equiv.sigmaSubtype i))
  simpa [Fintype.card_subtype] using h

theorem ccSquareTotal (n k : ℕ) (hk : 0<k) :
    ∑ i : Fin k, ccSize n k i ^ 2 =
      k * (n/k)^2 + (2*(n/k)+1)*(n%k) := by
  have hterm (i : Fin k) : ccSize n k i ^ 2 =
      (n/k)^2 + if i.val<n%k then 2*(n/k)+1 else 0 := by
    unfold ccSize
    split <;> ring
  simp_rw [hterm, sum_add_distrib]
  rw [sum_ite, sum_const, sum_const, card_univ, Fintype.card_fin,
    Fin.card_filter_val_lt, Nat.min_eq_right (Nat.mod_lt _ hk).le]
  simp [Nat.mul_comm]

open Finset
open scoped BigOperators
open D5.S3.Quantum.Information.ColoringGames.BolducJenningsClassicalValue

def ccAgree {n m : ℕ} (σ : Strategy n m) : ℕ :=
  (univ.filter fun x => σ.1 x = σ.2 x).card

def ccCollide {n m : ℕ} (σ : Strategy n m) : ℕ :=
  (univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).card

theorem ccCollideFiber {n m : ℕ} (σ : Strategy n m) :
    ccCollide σ =
      ∑ i : Fin m, (univ.filter fun x => σ.1 x=i).card *
        (univ.filter fun x => σ.2 x=i).card := by
  let S := univ.filter fun xy : Fin n × Fin n => σ.1 xy.1=σ.2 xy.2
  have h := card_eq_sum_card_fiberwise (s := S) (t := univ)
    (f := fun xy => σ.1 xy.1) (fun _ _ => mem_univ _)
  change S.card = _
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_product]
  congr 1
  ext xy
  simp only [S, mem_filter, mem_univ, true_and, mem_product]
  aesop

theorem ccDiag {n : ℕ} (F : Fin n → Prop) [DecidablePred F] :
    (univ.filter fun xy : Fin n × Fin n => xy.1=xy.2 ∧ F xy.1).card =
      (univ.filter F).card := by
  apply card_nbij (fun xy => xy.1)
  · intro xy h
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩
  · intro xy hx zw hz h
    have hxy := (mem_filter.mp hx).2.1
    have hzw := (mem_filter.mp hz).2.1
    exact Prod.ext h (hxy.symm.trans (h.trans hzw))
  · intro x hx
    exact ⟨(x,x),mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp hx).2⟩,rfl⟩

theorem ccWinFormula {n m : ℕ} (hn : 1 < n) (p : ℝ) (hp : p < 1) (σ : Strategy n m) :
    detWin p σ = probability n p ((1+tParam n p)*(ccAgree σ : ℝ)-ccCollide σ) := by
  let w := (1-p)/((n:ℝ)*((n:ℝ)-1))
  let v := p/(n:ℝ)
  have hsplit : detWin p σ =
      (∑ xy : Fin n × Fin n, if xy.1 ≠ xy.2 then w else 0) +
      (∑ xy : Fin n × Fin n, if xy.1=xy.2 ∧ σ.1 xy.1=σ.2 xy.1 then w+v else 0) -
      (∑ xy : Fin n × Fin n, if σ.1 xy.1=σ.2 xy.2 then w else 0) := by
    unfold detWin
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ⟨x,y⟩ _ => ?_
    by_cases h : x=y
    · subst y
      by_cases h' : σ.1 x=σ.2 x <;> simp [inputWeight,w,v,h']
    · by_cases h' : σ.1 x=σ.2 y <;> simp [inputWeight,w,h,h']
  rw [hsplit]
  have hd : (univ.filter fun xy : Fin n × Fin n => xy.1=xy.2).card = n := by
    have h := ccDiag (n:=n) (fun _ => True)
    simpa using h
  have ho : (univ.filter fun xy : Fin n × Fin n => xy.1≠xy.2).card = n*n-n := by
    rw [filter_not,card_sdiff_of_subset (filter_subset _ _),hd]
    simp
  have ha : (univ.filter fun xy : Fin n × Fin n => xy.1=xy.2 ∧ σ.1 xy.1=σ.2 xy.1).card=ccAgree σ :=
    ccDiag (fun x => σ.1 x=σ.2 x)
  simp only [sum_ite,sum_const,nsmul_eq_mul,mul_zero,add_zero,ho,ha]
  change ((n*n-n:ℕ):ℝ)*w+(ccAgree σ:ℝ)*(w+v)-(ccCollide σ:ℝ)*w =
    1-p+w*((1+tParam n p)*(ccAgree σ:ℝ)-ccCollide σ)
  unfold tParam
  have hnR : 1 < (n:ℝ) := by exact_mod_cast hn
  have hnN : n ≤ n*n := by nlinarith
  rw [Nat.cast_sub hnN]
  push_cast
  dsimp [w,v]
  field_simp
  ring

theorem ccCyclicScore {n m : ℕ} (hm : 0 < m) (t : ℝ) :
    (1+t)*(ccAgree (ccMod n m hm,ccMod n m hm):ℝ) -
      ccCollide (ccMod n m hm,ccMod n m hm) = (1+t)*(n:ℝ) - B m n := by
  have hA : ccAgree (ccMod n m hm,ccMod n m hm) = n := by simp [ccAgree]
  have hC : ccCollide (ccMod n m hm,ccMod n m hm) = B m n := by
    rw [ccCollideFiber]
    simp only [ccModFiber, ← pow_two,B]
    exact ccSquareTotal n m hm
  rw [hA,hC]

def ccBlock {n m : ℕ} (hm : 2 ≤ m) (s : ℕ) (fallback : Fin m) (x : Fin n) : Fin m :=
  if x.val < s then ⟨(x.val%(m-2)+2)%m,Nat.mod_lt _ (by omega)⟩ else fallback

theorem ccBlockAgree {n m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ n) :
    ccAgree (ccBlock (n:=n) hm s ⟨0,by omega⟩,ccBlock hm s ⟨1,by omega⟩)=s := by
  unfold ccAgree
  have he : (univ.filter fun x : Fin n =>
      ccBlock hm s ⟨0,by omega⟩ x = ccBlock hm s ⟨1,by omega⟩ x) =
    univ.filter fun x : Fin n => x.val < s := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    by_cases hx : x.val < s <;> simp [ccBlock,hx]
  change (univ.filter _).card=s
  rw [he,Fin.card_filter_val_lt,Nat.min_eq_right hs]

theorem ccBlockCollision {n m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ n)
    (hfeas : 0 < m-2 ∨ s=0) :
    ccCollide (ccBlock (n:=n) hm s ⟨0,by omega⟩,ccBlock hm s ⟨1,by omega⟩)=B (m-2) s := by
  rcases eq_or_ne (m-2) 0 with hd|hd
  · have hs0 : s=0 := hfeas.resolve_left (by omega)
    subst s
    simp [ccCollide,ccBlock,hd,B]
  have hpos : 0 < m-2 := Nat.pos_of_ne_zero hd
  let f := ccMod s (m-2) hpos
  let A := ccBlock (n:=n) hm s ⟨0,by omega⟩
  let C := ccBlock (n:=n) hm s ⟨1,by omega⟩
  have hmatch (x y : Fin n) :
      A x = C y ↔ ∃ (hx : x.val < s) (hy : y.val < s), f ⟨x.val,hx⟩=f ⟨y.val,hy⟩ := by
    have hmod (z : Fin n) : (z.val%(m-2)+2)%m=z.val%(m-2)+2 :=
      Nat.mod_eq_of_lt (by have h := Nat.mod_lt z.val hpos; omega)
    by_cases hx : x.val < s <;> by_cases hy : y.val < s <;>
      simp [A,C,ccBlock,hx,hy,hmod,f,ccMod,Fin.ext_iff]
  have heq : ccCollide (A,C)=ccCollide (f,f) := by
    symm
    unfold ccCollide
    refine card_nbij (fun xy : Fin s × Fin s => (Fin.castLE hs xy.1,Fin.castLE hs xy.2)) ?_ ?_ ?_
    · intro xy hxy
      exact mem_filter.mpr ⟨mem_univ _,(hmatch _ _).mpr ⟨xy.1.isLt,xy.2.isLt,(mem_filter.mp hxy).2⟩⟩
    · intro xy _ zw _ h
      exact Prod.ext (Fin.castLE_injective hs (congrArg Prod.fst h)) (Fin.castLE_injective hs (congrArg Prod.snd h))
    · intro xy hxy
      obtain ⟨hx,hy,h⟩ := (hmatch _ _).mp (mem_filter.mp hxy).2
      exact ⟨(⟨xy.1.val,hx⟩,⟨xy.2.val,hy⟩),mem_filter.mpr ⟨mem_univ _,h⟩,Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
  change ccCollide (A,C)=_
  rw [heq,ccCollideFiber]
  simp only [f,ccModFiber,← pow_two,B]
  exact ccSquareTotal s (m-2) hpos

open scoped BigOperators
open D5.S3.Quantum.Information.ColoringGames.BolducJenningsClassicalValue

theorem wishpool_solution : wishpool_target_prop := by
  intro n m p hm hmn hp hlo
  dsimp only
  let t := tParam n p
  let d := m-2
  let s := commonSize n d t
  let U := (1+t)*(n:ℝ)-(B m n:ℝ)
  let V := (1+t)*(s:ℝ)-(B d s:ℝ)
  let cyclic := ccMod n m (by omega)
  let block := ccBlock (n:=n) hm s
  let A : Strategy n m := (cyclic,cyclic)
  let C : Strategy n m := (block ⟨0,by omega⟩,block ⟨1,by omega⟩)
  intro w
  change mixedWin p w ≤ detWin p (if V ≤ U then A else C)
  have hn : 1 < n := by omega
  have hp1 : p < 1 := by
    have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hc : (2:ℝ)/((m:ℝ)+2) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < m+2)).mpr (by linarith)
    exact hlo.trans_le hc
  have hs : s ≤ n := min_le_left _ _
  have hfeas : 0 < d ∨ s=0 := by
    by_cases hd : d=0
    · right
      simp [s,commonSize,hd]
    · left; omega
  have hsync : detWin p A = probability n p U := by
    rw [ccWinFormula hn p hp1]
    change probability n p ((1+t)*(ccAgree A:ℝ)-ccCollide A)=_
    rw [show (1+t)*(ccAgree A:ℝ)-ccCollide A=U from ccCyclicScore (n:=n) (by omega) t]
  have hblock : detWin p C = probability n p V := by
    rw [ccWinFormula hn p hp1]
    change probability n p ((1+t)*(ccAgree C:ℝ)-ccCollide C)=_
    rw [show ccAgree C=s from ccBlockAgree hm hs,show ccCollide C=B d s from ccBlockCollision hm hs hfeas]
  have hmain := (result n m p hm hmn hp hlo).1
  change IsGreatest (Set.range (mixedWin (n:=n) (m:=m) p))
    (probability n p (max U V)) at hmain
  have hw := hmain.2 (Set.mem_range_self w)
  by_cases hh : V ≤ U
  · simpa [hh,hsync,max_eq_left hh] using hw
  · have hv : U ≤ V := le_of_not_ge hh
    simpa [hh,hblock,max_eq_right hv] using hw
