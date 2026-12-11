import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (p : ℝ) (hm : 2 ≤ m), m < n → 0 < p → p < (2 : ℝ) / ((m : ℝ) + 2) →
    let TablePair := (Fin n → Fin m) × (Fin n → Fin m)
    let weight (xy : Fin n × Fin n) : ℝ :=
      if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
    let win (tables : TablePair) : ℝ :=
      ∑ xy : Fin n × Fin n,
        if (xy.1 = xy.2 ↔ tables.1 xy.1 = tables.2 xy.2) then weight xy else 0
    let t := p * ((n : ℝ) - 1) / (1 - p)
    let d := m - 2
    let s := min n (d * ⌈t / 2⌉₊)
    let squareSum (k u : ℕ) : ℕ := k * (u / k) ^ 2 + (2 * (u / k) + 1) * (u % k)
    let syncScore := (1 + t) * (n : ℝ) - (squareSum m n : ℝ)
    let blockScore := (1 + t) * (s : ℝ) - (squareSum d s : ℝ)
    let cyclic (x : Fin n) : Fin m := ⟨x.val % m, Nat.mod_lt _ (by omega)⟩
    let block (fallback : Fin m) (x : Fin n) : Fin m :=
      if x.val < s then ⟨(x.val % d + 2) % m, Nat.mod_lt _ (by omega)⟩ else fallback
    let winner : TablePair :=
      if blockScore ≤ syncScore then (cyclic, cyclic)
      else (block ⟨0, by omega⟩, block ⟨1, by omega⟩)
    ∀ w : Convexity.StdSimplex ℝ TablePair,
      (∑ tables, w.weights tables * win tables) ≤ win winner
