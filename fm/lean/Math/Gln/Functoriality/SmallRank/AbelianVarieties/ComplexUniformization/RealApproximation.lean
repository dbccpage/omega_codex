import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ComplexStructures
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
open CategoryTheory NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
theorem realApproximation_holds₂ : RealApp := by
  intro c τ u hu w hw
  have hc := c.dat.central
  have hd := c.dat.dim
  have : CharZero c.B := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective c.k c.B)
  set φ : c.k →+* ℂ := c.I.φ.comp (algebraMap c.k Qb) with hφ
  have h1 : ∀ a, c.I.ψ (algebraMap c.k c.B a) = Matrix.scalar _ (φ a) := c.I.arch.1
  have h2 : ∀ b, c.I.ψ (star b) = (c.I.ψ b)ᴴ := c.I.arch.2
  have hN : 0 < c.D.N := by have := c.one_lt; omega
  have h3 : ∀ a, φ (star a) = conj (φ a) := fun a => by
    have e : star (algebraMap c.k c.B a) = algebraMap c.k c.B (star a) := by
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
    have := h2 (algebraMap c.k c.B a)
    rw [e, h1, h1] at this
    have := congrFun (congrFun this ⟨0, hN⟩) ⟨0, hN⟩
    simpa [Matrix.scalar_apply, conjTranspose_apply] using this
  have h4 : (φ c.b.ξ).im ≠ 0 := fun e => by
    have e1 := h3 c.b.ξ
    rw [c.b.ξ_star, map_neg] at e1
    have e2 : conj (φ c.b.ξ) = φ c.b.ξ := Complex.conj_eq_iff_im.2 e
    rw [e2] at e1
    have e3 : φ c.b.ξ = 0 := by
      have : (2 : ℂ) * φ c.b.ξ = 0 := by linear_combination -e1
      simpa using this
    exact c.b.ξ_ne ((map_eq_zero φ).1 e3)
  have : CharZero c.k := inferInstance
  exact UniformisationSurjectivity.real_app hd c.I.ψ (UniformisationSurjectivity.dense_psi hd φ c.I.ψ h1 (UniformisationSurjectivity.dense_phi φ c.b.ξ h4)) h2 τ.β τ.herm u w hu hw
end UnitaryShimuraModels
