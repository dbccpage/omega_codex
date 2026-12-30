import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeAverages
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def firstBasisVector {K : Type} [Field K] (r : ℕ) : Fin r → K := fun i => if i.val = 0 then 1 else 0

def SplitWhittakerPointwiseFormula : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∃ c : Fin 3 → kˣ, ∀ (ω ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (g₁ g₂ : Q.x.G (r' + 1)) (s : ℂ),
      ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ (((m + 1 : ℂ) - (r' + 1) - 1) / 2) *
        LocalCorrespondence.ev (fun h₁ => LocalCorrespondence.ev (fun h₂ => Q.SplitWhittakerOfTestFunction Φ h₁ h₂) (blockShiftPermMatrix (m + 1) (r' + 1) * upperLeftBlockEmbed (m + 1) g₂.val))
          (blockShiftPermMatrix (m + 1) (r' + 1) * upperLeftBlockEmbed (m + 1) g₁.val) =
      Q.splitProportionalityFactor c ω₁ ω₂ s * ∫ b : QL.Tri (r' + 1) → Q.x.K,
        LocalCorrespondence.hat Q.Dy (Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) Φ (Q.uT b * g₁.val) g₂.val) (firstBasisVector (r' + 1)) * conj (Q.splitUnipotentCharacter b)
        ∂Measure.pi fun _ => Q.splitQuotientMeasure

def SplitFoldingIdentity : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∃ c : Fin 3 → kˣ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ → ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ,
      ∃ (A : Finset (Q.x.G (r' + 1) × Q.x.G (r' + 1))) (w : Q.x.G (r' + 1) × Q.x.G (r' + 1) → ℂ) (C₀ : ℝ),
        (∀ g ∈ A, IsLocallyConstant (Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) Φ g.1.val g.2.val) ∧
          HasCompactSupport (Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) Φ g.1.val g.2.val)) ∧
        (∀ s : ℂ, C₀ < s.re → Q.SplitUnfoldedZetaIntegral (m + 1) (r' + 1) Φ W₁ W₂ s =
          ∑ g ∈ A, w g * ((‖g.1.val.det‖ * ‖g.2.val.det‖ : ℝ) : ℂ) ^ s *
            Q.flickerIntegral (fun h => W₁ (h * g.1)) (fun h => W₂ (h * g.2)) (Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) Φ g.1.val g.2.val) (2 * s)) ∧
        ∀ s : ℂ, s.re < -C₀ → Q.SplitDualZetaIntegral₂ (m + 1) (r' + 1) (Q.SplitWhittakerOfTestFunction Φ) W₁ W₂ s =
          Q.splitProportionalityFactor c ω₁ ω₂ s * ∑ g ∈ A, w g * ((‖g.1.val.det‖ * ‖g.2.val.det‖ : ℝ) : ℂ) ^ s *
            Q.dualFlickerIntegral (fun h => W₁ (h * g.1)) (fun h => W₂ (h * g.2)) (Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) Φ g.1.val g.2.val) (1 - 2 * s)

def SplitZetaContinuation : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ C' : ℝ,
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ,
      ∃ (d : ℕ) (cf : ℕ → ℂ), ∀ s : ℂ, C' < s.re →
        HasSum (fun n : ℕ => cf n * ((Q.x.q : ℂ) ^ (-s)) ^ n) (Q.SplitUnfoldedZetaIntegral (m + 1) (r' + 1) Φ W₁ W₂ s * ((Q.x.q : ℂ) ^ (-s)) ^ d)

def SplitWhittakerPointwiseAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitWhittakerPointwiseFormula (F := F) (k := k)
def SplitFoldingOfPointwise : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitWhittakerPointwiseFormula (F := F) (k := k) → SplitFoldingIdentity (F := F) (k := k)
def SplitZetaContinuationAll : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitZetaContinuation (F := F) (k := k)
def SplitCoprimeFoldingOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitFoldingIdentity (F := F) (k := k) → SplitZetaContinuation (F := F) (k := k) → SplitFoldingCoprime (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
