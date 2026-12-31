import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ColumnGluing
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

section Defs2
def ColMoveIntSt : Prop := ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → 0 < r → r < j → j < n → n < j + r →
  ∀ (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
  (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K)
  (f : (Fin (j - 1 + r - n + 1) → Q.x.K) → (Fin r → Q.x.K) → (Fin r → Q.x.K) → ℂ),
    Integrable (fun x : MixedParameterSpace Q n r j × (Fin (j - 1 + r - n + 1) → Q.x.K) =>
        MixedIntegrand Q n r j Φ a₁ a₂ (extendByColumn Q h U x.2) x.1 * f x.2 (firstColumn Q x.1.2.2.1.2) (firstColumn Q x.1.2.2.2.2))
      ((MixedParameterMeasure Q n r j).prod (Measure.pi fun _ => Q.splitQuotientMeasure)) →
    Integrable (fun x : MixedParameterSpace Q n r j × (Fin (j - 1 + r - n + 1) → Q.x.K) =>
        MixedIntegrand Q n r j Φ a₁ a₂ (extendByZeroColumn Q h U) x.1 * (Q.D.ψ (-(∑ i, lastRow Q x.1.1 i * cHat Q r x.2 i)) : ℂ) *
          f x.2 (cMat Q r x.2 *ᵥ (firstColumn Q x.1.2.2.1.2 - cHat Q r x.2)) (firstColumn Q x.1.2.2.2.2 - cHat Q r x.2))
      ((MixedParameterMeasure Q n r j).prod (Measure.pi fun _ => Q.splitQuotientMeasure))

def MixIntSt2 : Prop := SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) → ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ),
  2 * r < n → 0 < r → r < j → j < n → n < j + r → IsCompactMeasureNormalized Q.D → ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ),
  Q.Test ω Φ → ∀ η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g₁ g₂ : Q.x.G r,
  ∀ h : j - 1 + r - n + 1 + 1 = j + r - n + 1,
    Integrable (fun U : QL.Tri (j + r - n + 1) → Q.x.K => (∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val U q *
        SR Q n r j η g₁.val g₂.val U (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j) * conj (Q.splitUnipotentCharacter U))
      (Measure.pi fun _ => Q.splitQuotientMeasure) ∧
    ∀ᵐ U ∂(Measure.pi fun _ : QL.Tri (j - 1 + r - n + 1) => Q.splitQuotientMeasure),
      Integrable (fun x : MixedParameterSpace Q n r j × (Fin (j - 1 + r - n + 1) → Q.x.K) =>
        MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByColumn Q h U x.2) x.1 *
          (SR Q n r j η g₁.val g₂.val (extendByColumn Q h U x.2) (firstColumn Q x.1.2.2.1.2) (firstColumn Q x.1.2.2.2.2) *
            conj (if hc : 0 < j - 1 + r - n + 1 then (Q.D.ψ (x.2 ⟨j - 1 + r - n, by omega⟩) : ℂ) else 1)))
        ((MixedParameterMeasure Q n r j).prod (Measure.pi fun _ => Q.splitQuotientMeasure))
end Defs2

def XColMoveInt : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], ColMoveIntSt (F := F) (k := k)
def XMixInt2 : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], MixIntSt2 (F := F) (k := k)
def XRedC3 : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  ColMoveSt (F := F) (k := k) → ColMoveIntSt (F := F) (k := k) → FourSt (F := F) (k := k) → MixIntSt2 (F := F) (k := k) →
  RedCSt (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
