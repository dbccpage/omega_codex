import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def HaarBallSt : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x), ∃ γ : ℝ, ∀ j : ℕ,
  D.dx {a : x.K | ‖a‖ ≤ (x.q : ℝ) ^ j} ≤ ENNReal.ofReal (γ ^ (j + 1))

def SplitOrbitalIntegrandSupport : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G), ∃ κ : ℕ,
  ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → IsUnitaryCharacter₂ ω →
  ∃ (β : ℕ) (B : ℝ), (∀ s, ‖Φ s‖ ≤ B) ∧
  ∀ (z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) (μ₁ μ₂ : Fin (r' + 1) → ℤ) (k₁ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1))
    (p : (QL.TA (m + 1) (r' + 1) → Q.x.K) × (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))),
    Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
      (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p ≠ 0 →
    ∑ i, μ₁ i - ∑ i, μ₂ i ≤ (m + 1 : ℤ) * μ₁ (Fin.last r') + β ∧
    ∑ i, μ₂ i - ∑ i, μ₁ i ≤ (m + 1 : ℤ) * μ₂ (Fin.last r') + β ∧
    let R : ℝ := (Q.x.q : ℝ) ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β)
    (∀ i, ‖z.1 i‖ ≤ R ∧ ‖z.2 i‖ ≤ R) ∧ (∀ t, ‖p.1 t‖ ≤ R) ∧ (∀ t, ‖p.2.1.1 t‖ ≤ R) ∧ (∀ t, ‖p.2.1.2 t‖ ≤ R) ∧
      (∀ t, ‖p.2.2.1 t‖ ≤ R) ∧ (∀ t, ‖p.2.2.2 t‖ ≤ R)

def SplitAbsConvergentOfSupport : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  WGaugeUSt → HaarBallSt → SplitOrbitalIntegrandSupport (F := F) (k := k) → SplitAbsConvergenceUnitary (F := F) (k := k)

def HaarBall : Prop := HaarBallSt
def SplitIntegrandSupportAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitalIntegrandSupport (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
