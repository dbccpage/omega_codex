import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.Matrix

noncomputable section

namespace PadicSections
namespace G

open Matrix

theorem autMatrixBaseChange_eq {l : ℕ} [Fact l.Prime] {M E : Type} [AddCommGroup M] [Module ℤ_[l] M]
    [Field E] [Algebra ℚ_[l] E] {r : ℕ} (b : Module.Basis (Fin r) ℤ_[l] M) (x : M ≃ₗ[ℤ_[l]] M) :
    AutMatrixBaseChange (E := E) b x = ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom).mapMatrix
      (LinearMap.toMatrixAlgEquiv b (x : M →ₗ[ℤ_[l]] M)) := rfl

theorem autMatrixBaseChange_of_involution_relation {l : ℕ} [Fact l.Prime] {M E : Type} [AddCommGroup M] [Module ℤ_[l] M]
    [Field E] [Algebra ℚ_[l] E] {r : ℕ} (b : Module.Basis (Fin r) ℤ_[l] M) (io y : M ≃ₗ[ℤ_[l]] M)
    (h : ∀ x : M, io (y x - x) + (y x - x) = 0) :
    (AutMatrixBaseChange (E := E) b io + 1) * (AutMatrixBaseChange (E := E) b y - 1) = 0 := by
  have e : ((io : M →ₗ[ℤ_[l]] M) + 1) * ((y : M →ₗ[ℤ_[l]] M) - 1) = 0 := by
    ext x
    simpa using h x
  rw [autMatrixBaseChange_eq, autMatrixBaseChange_eq, ← map_one (((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom).mapMatrix),
    ← map_one (LinearMap.toMatrixAlgEquiv b), ← map_add, ← map_sub, ← map_mul, ← map_add, ← map_sub,
    ← map_mul, e, map_zero, map_zero]

theorem mul_weightedSum_eq_of_involutive {E G : Type} [Field E] [Group G] [Fintype G] {r : ℕ}
    (T : G →* Matrix (Fin r) (Fin r) E) (θ : G → E) (I : Matrix (Fin r) (Fin r) E) (σ : G → G)
    (hσ : Function.Involutive σ) (hI : ∀ h, I * T h = T (σ h) * I) (c : E) :
    I * (c • ∑ h, θ h • T h) = (c • ∑ h, θ (σ h) • T h) * I := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, hI]
  exact Fintype.sum_equiv hσ.toPerm _ _ fun h => by simp [hσ h]

end G
end PadicSections
