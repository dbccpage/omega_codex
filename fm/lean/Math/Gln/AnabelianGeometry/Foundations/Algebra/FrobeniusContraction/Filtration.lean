import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace DenominatorFiltration

open Polynomial StableImageTrace

variable {R : Type} [CommRing R] {Y : Finset R}

theorem smul_eq (r : R) (x : A0 R Y) : r • x = algebraMap R[X] (A0 R Y) (C r) * x := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R R[X] (A0 R Y), Polynomial.algebraMap_apply]
  simp

theorem isUnit_E : IsUnit (algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a))) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem natDeg_E : (X * ∏ a ∈ Y, (X - C a) : R[X]).natDegree ≤ Y.card + 1 := by
  calc (X * ∏ a ∈ Y, (X - C a) : R[X]).natDegree
      ≤ (X : R[X]).natDegree + (∏ a ∈ Y, (X - C a) : R[X]).natDegree := natDegree_mul_le
    _ ≤ 1 + Y.card := by
        refine add_le_add natDegree_X_le ((natDegree_prod_le _ _).trans ?_)
        simpa using Finset.sum_le_card_nsmul Y (fun a => (X - C a : R[X]).natDegree) 1
          (fun a _ => natDegree_X_sub_C_le a)
    _ = Y.card + 1 := by ring

theorem mem_FN_of_mul_pow_eq_algebraMap (L : ℕ) (P : R[X]) (hP : P.natDegree ≤ L * (Y.card + 2)) (z : A0 R Y)
    (hz : z * algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a)) ^ L = algebraMap R[X] (A0 R Y) P) :
    z ∈ PoleOrderFiltrationStep R Y L := by
  set e := algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a)) with he
  have hu : IsUnit (e ^ L) := isUnit_E.pow L
  set v : A0 R Y := ((hu.unit⁻¹ : (A0 R Y)ˣ) : A0 R Y) with hv
  have hve : v * e ^ L = 1 := by rw [hv]; exact hu.val_inv_mul
  have hzv : z = v * algebraMap R[X] (A0 R Y) P := by
    rw [← hz, mul_comm z, ← mul_assoc, hve, one_mul]
  have hP' := as_sum_range_C_mul_X_pow P
  rw [hzv, hP', map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  have h1 : v * algebraMap R[X] (A0 R Y) (C (P.coeff i) * X ^ i) = P.coeff i • (v * yA R Y ^ i) := by
    rw [smul_eq, map_mul, map_pow]; ring
  rw [h1]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, ?_⟩)
  · have := Finset.mem_range.mp hi; omega
  · rw [mul_comm v, mul_assoc, hve, mul_one]

theorem mono {L L' : ℕ} (h : L ≤ L') : PoleOrderFiltrationStep R Y L ≤ PoleOrderFiltrationStep R Y L' := by
  unfold PoleOrderFiltrationStep
  rw [Submodule.span_le]
  rintro z ⟨j, hj, hz⟩
  apply mem_FN_of_mul_pow_eq_algebraMap L' (X ^ j * (X * ∏ a ∈ Y, (X - C a)) ^ (L' - L))
  · refine natDegree_mul_le.trans ?_
    have h1 := natDegree_X_pow_le (R := R) j
    have h2 := (natDegree_pow_le (p := (X * ∏ a ∈ Y, (X - C a) : R[X])) (n := L' - L)).trans
      (Nat.mul_le_mul_left (L' - L) (natDeg_E (Y := Y)))
    have h3 : j + (L' - L) * (Y.card + 1) ≤ L' * (Y.card + 2) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.add_sub_cancel_left]
      have : (L + k) * (Y.card + 2) = L * (Y.card + 2) + k * (Y.card + 1) + k := by ring
      omega
    omega
  · rw [show L' = L + (L' - L) by omega, pow_add, ← mul_assoc, hz, Nat.add_sub_cancel_left,
      (algebraMap R[X] (A0 R Y)).map_mul (X ^ j), map_pow (algebraMap R[X] (A0 R Y)) X j,
      map_pow (algebraMap R[X] (A0 R Y)) (X * ∏ a ∈ Y, (X - C a))]

end DenominatorFiltration
end G
end PadicSections
