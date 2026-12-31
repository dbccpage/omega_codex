import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.SupportAndVolumes
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def SplitWeightedAbsConvergent : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∃ M₀ : ℝ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → IsUnitaryCharacter₂ ω →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, ∀ s : ℂ, M₀ ≤ s.re →
      (∫⁻ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K), ∑' μ₁ : Fin (r' + 1) → ℤ, ∑' μ₂ : Fin (r' + 1) → ℤ,
        ∫⁻ k₁ : RamanujanSelberg.KO Q.x.v (r' + 1), ∫⁻ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1),
          (‖(∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₁ i)) * ∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₂ i)‖₊ : ENNReal) *
          (∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
            (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p‖₊ : ENNReal)
            ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1)) *
          (‖LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val)‖₊ : ENNReal) * (‖LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val)‖₊ : ENNReal) *
          ENNReal.ofReal ((‖(diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val).det‖ * ‖(diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val).det‖) ^ (s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2))
          ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1)
        ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) < ⊤

def SplitWeightedAbsConvergentOfSupport : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], WGaugeUSt → HaarBallSt → SplitOrbitalIntegrandSupport (F := F) (k := k) → SplitWeightedAbsConvergent (F := F) (k := k)
def SplitFubiniOfWeightedConvergent : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitWeightedAbsConvergent (F := F) (k := k) → SplitFubiniUnitary (F := F) (k := k)
def SplitUnfoldingOfWeightedConvergent : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitWeightedAbsConvergent (F := F) (k := k) → SplitPointwiseUnfolding (F := F) (k := k) → SplitUnfoldingUnitary (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
