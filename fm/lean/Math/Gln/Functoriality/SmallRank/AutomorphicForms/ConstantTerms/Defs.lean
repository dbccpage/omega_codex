import Mathlib

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Matrix

def Rows {A : Type} [CommRing A] {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ i j : Fin n, k ≤ (i : ℕ) → j ≤ i → M i j = if j = i then 1 else 0

lemma Rows.mul {A : Type} [CommRing A] {n k : ℕ} {M M' : Matrix (Fin n) (Fin n) A}
    (h : Rows k M) (h' : Rows k M') : Rows k (M * M') := by
  intro i j hi hj
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [h i i hi le_rfl, if_pos rfl, one_mul, h' i j hi hj]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with hl' | hl'
    · rw [h i l hi hl'.le, if_neg hl, zero_mul]
    · rw [h' l j (hi.trans hl'.le) (hj.trans hl'.le), if_neg (hj.trans_lt hl').ne, mul_zero]
  · simp

lemma Rows.inv {A : Type} [CommRing A] {n k : ℕ} {M M' : Matrix (Fin n) (Fin n) A}
    (h : Rows k M) (hM : M * M' = 1) : Rows k M' := by
  have key : ∀ d : ℕ, ∀ i j : Fin n, n - d ≤ i → k ≤ (i : ℕ) → j ≤ i →
      M' i j = if j = i then 1 else 0 := by
    intro d
    induction d with
    | zero => intro i j hi; have := i.2; omega
    | succ d ih =>
      intro i j hd hi hj
      have h1 := congrFun (congrFun hM i) j
      rw [Matrix.mul_apply, Finset.sum_eq_single i, h i i hi le_rfl, if_pos rfl, one_mul] at h1
      · rw [h1, Matrix.one_apply]; simp only [eq_comm]
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with hl' | hl'
        · rw [h i l hi hl'.le, if_neg hl, zero_mul]
        · rw [ih l j (by have := Fin.lt_def.mp hl'; omega) (hi.trans hl'.le) (hj.trans hl'.le),
            if_neg (hj.trans_lt hl').ne, mul_zero]
      · simp
  intro i j hi hj
  exact key n i j (by omega) hi hj

def rowGrp (n k : ℕ) (A : Type) [CommRing A] : Subgroup (GL (Fin n) A) where
  carrier := {a | Rows k (a : Matrix (Fin n) (Fin n) A)}
  mul_mem' ha hb := Rows.mul ha hb
  one_mem' i j _ _ := by simp [Matrix.one_apply, eq_comm]
  inv_mem' {a} ha := Rows.inv ha a.mul_inv

abbrev NN (n : ℕ) (A : Type) [CommRing A] : Subgroup (GL (Fin n) A) := rowGrp n 0 A

end CellEstimates.MirabolicSeriesAndConstantTerms
