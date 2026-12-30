import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.StableLatticeStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.TraceSquaredOverDet
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.CoefficientField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.Representation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.Continuity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.Idempotent
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.Weight

noncomputable section

namespace PadicSections
namespace G

open Matrix

theorem isPadicIntIntegral_algebraMap_coe (l : ℕ) [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    (c : ℤ_[l]) : IsPadicIntIntegral l ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom c) :=
  ⟨Polynomial.X - Polynomial.C c, Polynomial.monic_X_sub_C c, by simp⟩

theorem linearMap_matrix_eq_sum_single {E : Type} [Field E] {r : ℕ}
    (L : Matrix (Fin r) (Fin r) E →ₗ[E] E) (N : Matrix (Fin r) (Fin r) E) :
    L N = ∑ k, ∑ k', N k k' * L (Matrix.single k k' 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single N]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [show Matrix.single k k' (N k k') = N k k' • Matrix.single k k' (1 : E) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

def AutMatrixBaseChange {l : ℕ} [Fact l.Prime] {M E : Type} [AddCommGroup M] [Module ℤ_[l] M]
    [Field E] [Algebra ℚ_[l] E] {r : ℕ} (b : Module.Basis (Fin r) ℤ_[l] M) :
    (M ≃ₗ[ℤ_[l]] M) →* Matrix (Fin r) (Fin r) E where
  toFun x := (LinearMap.toMatrix b b (x : M →ₗ[ℤ_[l]] M)).map
    ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom)
  map_one' := by
    rw [show ((1 : M ≃ₗ[ℤ_[l]] M) : M →ₗ[ℤ_[l]] M) = LinearMap.id from rfl,
      LinearMap.toMatrix_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' x y := by
    rw [show ((x * y : M ≃ₗ[ℤ_[l]] M) : M →ₗ[ℤ_[l]] M) =
      (x : M →ₗ[ℤ_[l]] M) ∘ₗ (y : M →ₗ[ℤ_[l]] M) from rfl, LinearMap.toMatrix_comp b b b]
    exact Matrix.map_mul

theorem autMatrixBaseChange_trace {l : ℕ} [Fact l.Prime] {M E : Type} [AddCommGroup M] [Module ℤ_[l] M]
    [Field E] [Algebra ℚ_[l] E] {r : ℕ} (b : Module.Basis (Fin r) ℤ_[l] M)
    (x : M ≃ₗ[ℤ_[l]] M) :
    Matrix.trace (AutMatrixBaseChange (E := E) b x) =
      (algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom
        (LinearMap.trace ℤ_[l] M (x : M →ₗ[ℤ_[l]] M)) := by
  rw [LinearMap.trace_eq_matrix_trace ℤ_[l] b]
  simp [AutMatrixBaseChange, Matrix.trace, map_sum]

end G
end PadicSections
