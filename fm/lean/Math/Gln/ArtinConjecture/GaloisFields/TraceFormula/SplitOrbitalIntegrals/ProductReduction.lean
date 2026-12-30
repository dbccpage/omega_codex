import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.MixedParameters
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def StepLeftSideProductForm {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] : Prop :=
  SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) → ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → 0 < r →
  r < j → j < n → n < j + r →
  IsCompactMeasureNormalized Q.D → ∃ e : ℤ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ), Q.Test ω Φ →
  ∀ η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g₁ g₂ : Q.x.G r,
  ∀ (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K),
    (∫ q, η q.2 * (Φ ((lowerUnipotentRow n r j q.2.1)⁻¹ *
        ((Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2 *
          upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * g₁.val))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
          (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * lowerUnipotentRow n r j q.2.2) *
        (conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2)) *
          Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2)))
      ∂((Q.FactoredOrbitalMeasure n r (j - 1)).prod (mu2 Q r))) =
      ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) * ((‖(2 : Q.x.K) * Q.dv‖ ^ ((e : ℝ) + (r + n - j : ℕ) / 2) : ℝ) : ℂ) *
      ∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U) q *
        SL Q n r j η g₁.val g₂.val U (lastRow Q q.1) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j

def StepLeftSideProductFormAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], StepLeftSideProductForm (F := F) (k := k)
def SplitStepPosOfLeftProductForm : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], StepLeftSideProductForm (F := F) (k := k) → RedCSt (F := F) (k := k) → SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) →
  SplitFactoredStepPos (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
