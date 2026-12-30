import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.LevelMerge
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.MixedParameters
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
section Defs
variable {G : Glob F k} (Q : QS G)

def PhiEta (n r j : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ)
    (s : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  ∫ x, η x * Φ ((lowerUnipotentRow n r j x.1)⁻¹ * s * lowerUnipotentRow n r j x.2) ∂mu2 Q r
def PhiEtaP (n r j : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ)
    (s : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  ∫ z, (∫ x, η x * (Q.D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ) ∂mu2 Q r) *
    Φ ((upperUnipotentColumn n r j z.1)⁻¹ * s * upperUnipotentColumn n r j z.2) ∂mu2 Q r

end Defs

def RedRSt : Prop := SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) → ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → 0 < r → r < j → j < n → n < j + r →
  IsCompactMeasureNormalized Q.D → ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ), Q.Test ω Φ →
  ∀ η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g₁ g₂ : Q.x.G r,
  ∀ U : QL.Tri (j + r - n + 1) → Q.x.K,
    (∫ p, Q.FactoredOrbitalIntegrand n r j (PhiEtaP Q n r j Φ η) g₁.val g₂.val U p ∂Q.FactoredOrbitalMeasure n r j) =
      ∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val U q * SR Q n r j η g₁.val g₂.val U (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j

def RedLSt : Prop := SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) → ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → 0 < r → r < j → j < n → n < j + r →
  IsCompactMeasureNormalized Q.D → ∃ e : ℤ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ), Q.Test ω Φ →
  ∀ η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g₁ g₂ : Q.x.G r,
  ∀ (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K),
    (∫ p, Q.FactoredOrbitalIntegrand n r (j - 1) (PhiEta Q n r j Φ η) g₁.val g₂.val U p ∂Q.FactoredOrbitalMeasure n r (j - 1)) =
      ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) * ((‖(2 : Q.x.K) * Q.dv‖ ^ ((e : ℝ) + (r + n - j : ℕ) / 2) : ℝ) : ℂ) *
      ∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U) q *
        SL Q n r j η g₁.val g₂.val U (lastRow Q q.1) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j

end ArtinGaloisProofs.SplitOrbitStepPositive
