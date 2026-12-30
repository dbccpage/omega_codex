import Gln.AnabelianGeometry.Foundations.LieTheory.PadicLieAlgebra.MatrixEndomorphism
import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.LieStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module LinearMap Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Sl
variable (p : ℕ) [Fact p.Prime] (F0 : Type) [Field F0] [Algebra ℚ_[p] F0]

theorem sl2_bracket_upper_eq :
    (2 : ℚ_[p])⁻¹ • ⁅⁅!![(0 : F0), 1; 0, 0], !![(0 : F0), 0; 1, 0]⁆, !![(0 : F0), 1; 0, 0]⁆ =
      !![(0 : F0), 1; 0, 0] := by
  have h2 : (2 : F0) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ_[p] F0) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have hs : ∀ x : F0, (2 : ℚ_[p])⁻¹ • x = x / 2 := fun x => by
    rw [Algebra.smul_def, map_inv₀, map_ofNat, div_eq_inv_mul]
  rw [Ring.lie_def, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs] <;>
    field_simp <;> ring

theorem sl2_bracket_lower_eq :
    -((2 : ℚ_[p])⁻¹ • ⁅⁅!![(0 : F0), 1; 0, 0], !![(0 : F0), 0; 1, 0]⁆, !![(0 : F0), 0; 1, 0]⁆) =
      !![(0 : F0), 0; 1, 0] := by
  have h2 : (2 : F0) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ_[p] F0) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have hs : ∀ x : F0, (2 : ℚ_[p])⁻¹ • x = x / 2 := fun x => by
    rw [Algebra.smul_def, map_inv₀, map_ofNat, div_eq_inv_mul]
  rw [Ring.lie_def, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs] <;>
    field_simp <;> ring

end Sl

end Hzk
end G
end PadicSections
