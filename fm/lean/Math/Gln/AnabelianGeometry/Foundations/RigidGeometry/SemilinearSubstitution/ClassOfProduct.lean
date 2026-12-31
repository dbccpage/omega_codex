import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.TwoLifts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.NearPointDifferences
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.DifferenceQuotientClass
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.TiltSum
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section U5Uf
variable {K : Type} [NormedCommRing K]

theorem norm_le_one_of_oneUnit₂ (C : Ce K) {x : K} (hx : U1 x) : ‖x‖ ≤ 1 := by
  haveI : IsUltrametricDist K := C.um.1
  have : x = (x - 1) + 1 := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.le C.um.2.2.1)

theorem oneUnit_mul₃ (C : Ce K) {x y : K} (hx : U1 x) (hy : U1 y) : U1 (x * y) := by
  haveI : IsUltrametricDist K := C.um.1
  show ‖x * y - 1‖ < 1
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  exact lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_oneUnit₂ C hx))) hy

theorem one_mem_one_units : U1 (1 : K) := by show ‖(1 : K) - 1‖ < 1; simp

theorem oneUnit_pow₃ (C : Ce K) {x : K} (hx : U1 x) (k : ℕ) : U1 (x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact one_mem_one_units
  | succ k ih => rw [pow_succ]; exact oneUnit_mul₃ C ih hx

theorem oneUnit_prod (C : Ce K) {ι : Type} (F : Finset ι) (x : ι → K) (h : ∀ q ∈ F, U1 (x q)) : U1 (∏ q ∈ F, x q) := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_mem_one_units
  | insert q F hq ih =>
    rw [Finset.prod_insert hq]
    exact oneUnit_mul₃ C (h q (Finset.mem_insert_self q F)) (ih fun q' h' => h q' (Finset.mem_insert_of_mem h'))

theorem class_pow_eq_smul (C : Ce K) (hN1 : N1) {x : K} (hx : IsUnit x) (k : ℕ) : C.cl (x ^ k) = k • C.cl x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_smul]
    exact class_eq_zero_of_mem_A_or_B hN1 C (one_mem_one_units) (Or.inl C.A.one_mem)
  | succ k ih => rw [pow_succ, ((hN1 K C).2.1 _ _ (hx.pow k) hx).1, ih, succ_nsmul]

theorem class_prod_eq_sum (C : Ce K) (hN1 : N1) {ι : Type} (F : Finset ι) (x : ι → K) (h : ∀ q ∈ F, U1 (x q)) :
    C.cl (∏ q ∈ F, x q) = ∑ q ∈ F, C.cl (x q) := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact class_eq_zero_of_mem_A_or_B hN1 C (one_mem_one_units) (Or.inl C.A.one_mem)
  | insert q F hq ih =>
    have h' : ∀ q' ∈ F, U1 (x q') := fun q' h' => h q' (Finset.mem_insert_of_mem h')
    have hF : IsUnit (∏ q ∈ F, x q) := principalUnit_isUnit C (oneUnit_prod C F x h')
    rw [Finset.prod_insert hq, Finset.sum_insert hq,
      ((hN1 K C).2.1 _ _ (principalUnit_isUnit C (h q (Finset.mem_insert_self q F))) hF).1, ih h']

end U5Uf
end PadicSections.G.LocalCurveModels
