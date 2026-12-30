import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.LevelGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_schrodMat_one_and_schrodMat_mul

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

namespace SchrodingerRepresentation
namespace HeisHom

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (B : Type) [CommRing B] (ω : B)

theorem schrod_single (z : Heis δ d) (y x : LevelGroupAuxType δ) :
    schrod δ d B ω z (Pi.single y 1) x =
      if x = y + z.h then omegaPow d B ω z.a * omegaPow d B ω (pair δ d z.k y) else 0 := by
  rw [schrod_apply]
  by_cases hx : x = y + z.h
  · subst hx
    rw [if_pos rfl, thetaChar, add_sub_cancel_right, Pi.single_eq_same, mul_one]
  · have : x - z.h ≠ y := fun h' => hx (by rw [← h']; abel)
    simp [this, hx]

theorem schrodMat_eq_submatrix (hω : ω ^ (2 * d) = 1) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ) (z : Heis δ d) :
    schrodMat δ d B ω e z =
      (LinearMap.toMatrix (Pi.basisFun B (LevelGroupAuxType δ)) (Pi.basisFun B (LevelGroupAuxType δ)) (schrod δ d B ω z)).submatrix e e := by
  ext i j
  rw [Matrix.submatrix_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, schrod_single,
    schrodMat_apply]
  by_cases hij : e i = e j + z.h
  · rw [if_pos hij, if_pos hij, omegaPow_add d B ω hω]
  · rw [if_neg hij, if_neg hij]

end SchrodingerRepresentation.HeisHom

open SchrodingerRepresentation.HeisHom in
theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (B : Type) [CommRing B] (ω : B) (hω : ω ^ (2 * d) = 1)
    {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ) :
    schrodMat δ d B ω e 1 = 1 ∧
      ∀ z z' : Heis δ d, schrodMat δ d B ω e (z * z') = schrodMat δ d B ω e z * schrodMat δ d B ω e z' := by
  refine ⟨?_, fun z z' => ?_⟩
  · rw [schrodMat_eq_submatrix δ d B ω hω e, schrod_one, LinearMap.toMatrix_id, Matrix.submatrix_one_equiv]
  · rw [schrodMat_eq_submatrix δ d B ω hω e, schrodMat_eq_submatrix δ d B ω hω e, schrodMat_eq_submatrix δ d B ω hω e,
      schrod_mul δ d B ω hω, LinearMap.toMatrix_comp (Pi.basisFun B (LevelGroupAuxType δ)) (Pi.basisFun B (LevelGroupAuxType δ)) (Pi.basisFun B (LevelGroupAuxType δ)),
      Matrix.submatrix_mul_equiv]
end S_AlgebraicGeometry_ThetaLevel_schrodMat_one_and_schrodMat_mul
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

theorem AlgebraicGeometry.ThetaLevel.schrodMat_one_and_schrodMat_mul
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (B : Type) [CommRing B] (ω : B) (hω : ω ^ (2 * d) = 1)
    {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ) :
    schrodMat δ d B ω e 1 = 1 ∧
      ∀ z z' : Heis δ d, schrodMat δ d B ω e (z * z') = schrodMat δ d B ω e z * schrodMat δ d B ω e z' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_schrodMat_one_and_schrodMat_mul.solution
end
