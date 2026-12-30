import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Matrix

variable {Q : Type} [CommRing Q] {n : ℕ}

theorem det_updateRow_single_mul_comm (M : Matrix (Fin n) (Fin n) Q) (x : Fin n → Q) (i0 : Fin n)
    (hM : ∀ i, i ≠ i0 → (M *ᵥ x) i = 0) (j k : Fin n) :
    (M.updateRow i0 (Pi.single j 1)).det * x k = x j * (M.updateRow i0 (Pi.single k 1)).det := by
  classical
  set M' := M.updateRow i0 (Pi.single j 1) with hM'
  have hv : M' *ᵥ x = Pi.single i0 (x j) := by
    ext i
    by_cases hi : i = i0
    · subst hi
      simp [M', Matrix.mulVec, updateRow_self, single_dotProduct]
    · have : (M' *ᵥ x) i = (M *ᵥ x) i := by
        simp [M', Matrix.mulVec, updateRow_ne hi]
      rw [this, hM i hi, Pi.single_eq_of_ne hi]
  have h1 : M'.adjugate *ᵥ (M' *ᵥ x) = M'.det • x := by
    rw [Matrix.mulVec_mulVec, adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 := congrFun h1 k
  have h3 : (M'.adjugate *ᵥ Pi.single i0 (x j)) k = M'.adjugate k i0 * x j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hv, h3, Pi.smul_apply, smul_eq_mul, adjugate_apply, hM', updateRow_idem] at h2
  rw [← h2, mul_comm]

theorem det_updateRow_koszul_eq_zero (M : Matrix (Fin n) (Fin n) Q) (x : Fin n → Q) (i0 : Fin n)
    (hM : ∀ i, i ≠ i0 → (M *ᵥ x) i = 0) (a : Fin n → Fin n → Q) :
    (M.updateRow i0 (fun l => ∑ j, (a j l - a l j) * x j)).det = 0 := by
  classical
  rw [det_eq_sum_mul_adjugate_row _ i0]
  simp only [updateRow_self, adjugate_apply, updateRow_idem]
  have h2 : ∀ l j : Fin n, a l j * x j * (M.updateRow i0 (Pi.single l 1)).det =
      a l j * x l * (M.updateRow i0 (Pi.single j 1)).det := by
    intro l j
    rw [mul_assoc, mul_assoc, mul_comm (x j), det_updateRow_single_mul_comm M x i0 hM l j]
  simp only [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => (h2 i l).symm

theorem det_eq_of_sub_koszul (T T0 : Matrix (Fin n) (Fin n) Q) (x : Fin n → Q)
    (hT : T *ᵥ x = 0) (hT0 : T0 *ᵥ x = 0)
    (hsyz : ∀ i, ∃ a : Fin n → Fin n → Q, T0 i - T i = fun l => ∑ j, (a j l - a l j) * x j) :
    T.det = T0.det := by
  classical
  let U : Finset (Fin n) → Matrix (Fin n) (Fin n) Q :=
    fun s => Matrix.of fun i => if i ∈ s then T0 i else T i
  have hU : ∀ s, U s *ᵥ x = 0 := by
    intro s
    ext i
    by_cases hi : i ∈ s
    · have := congrFun hT0 i
      simpa [U, Matrix.mulVec, hi] using this
    · have := congrFun hT i
      simpa [U, Matrix.mulVec, hi] using this
  have key : ∀ s, (U s).det = T.det := by
    intro s
    induction s using Finset.induction_on with
    | empty => congr 1
    | insert i s hi ih =>
      obtain ⟨a, ha⟩ := hsyz i
      have e : U (insert i s) = (U s).updateRow i (T i + (T0 i - T i)) := by
        ext i' j
        by_cases h : i' = i
        · subst h; simp [U]
        · simp [U, h]
      rw [e, det_updateRow_add, ha, det_updateRow_koszul_eq_zero (U s) x i (fun i' _ => congrFun (hU s) i') a,
        add_zero]
      have : T i = U s i := by ext j; simp [U, hi]
      rw [this, updateRow_eq_self, ih]
  rw [← key Finset.univ]
  congr 1
  ext i j
  simp [U]

end G
end PadicSections
