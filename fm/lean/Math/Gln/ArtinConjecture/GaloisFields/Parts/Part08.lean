import Gln.ArtinConjecture.GaloisFields.Parts.Part07
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz

def dn {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (σ : ℝ)
    (i : ArtinGalois.PW.Fam Tw) {m : ℕ} (π : Fin m → (ArtinGalois.PW.base T).Form) (t : Fin m → ℝ) : ℂ :=
  (∏ a, om T Tw n gc i (π a) (line σ t a)) *
    ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (π a, line σ t a) (π b, line σ t b) else 1

def QBad : Prop := Hyp → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ A : ℕ, 1 ≤ A →
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C₁ : ℝ, C₀ ≤ C₁ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants, ∃ K₁ T₀ : ℝ, ∀ i : ArtinGalois.PW.Fam Tw, T₀ ≤ Tw.T i.1 → ∀ r ∈ Finset.Icc 1 (2 * A + 1),
    ∑' c : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, {t | Tw.T i.1 ^ C₁ ≤ Cc c.2.1 t}.indicator
      (fun t => ENNReal.ofReal ‖dn T Tw n gc (th (2 * A + 1) / 20) i c.2.1 t‖) t ≤
    ENNReal.ofReal (K₁ * Tw.X i.1 ^ (-(3 * A : ℝ)))

def QMean : Prop := Hyp → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ A : ℕ, 1 ≤ A →
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants,
  ∃ K₁ T₀ : ℝ, ∀ i : ArtinGalois.PW.Fam Tw, T₀ ≤ Tw.T i.1 → ∀ f ∈ (W0 T Tw n gc).LenK i (Tw.X i.1 ^ A),
  ∀ (m : ℕ) (π : Fin m → (ArtinGalois.PW.base T).Form), ∑ a, (ArtinGalois.PW.base T).rank (π a) ≤ 2 * A + 1 →
    Continuous (fun t : Fin m → ℝ => (W0 T Tw n gc).placewiseMean i f
      ((W0 T Tw n gc).J (List.ofFn fun a => (π a, line (th (2 * A + 1) / 20) t a)))) ∧
    ∀ t : Fin m → ℝ, ‖(W0 T Tw n gc).placewiseMean i f
      ((W0 T Tw n gc).J (List.ofFn fun a => (π a, line (th (2 * A + 1) / 20) t a)))‖ ≤
      K₁ * Tw.X i.1 ^ (2 * A : ℝ) * (W0 T Tw n gc).integralLpNorm 2 f

def QCont : Prop := Hyp → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ A : ℕ, 1 ≤ A →
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw) (m : ℕ)
    (π : Fin m → (ArtinGalois.PW.base T).Form), ∑ a, (ArtinGalois.PW.base T).rank (π a) ≤ 2 * A + 1 →
    Continuous (dn T Tw n gc (th (2 * A + 1) / 20) i π)

def QFin : Prop := Hyp → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k →
  (∀ π, 1 ≤ (ArtinGalois.PW.base T).rank π ∧ 1 ≤ (ArtinGalois.PW.base T).cond π) ∧
  ∀ (R : ℕ) (Q : ℝ), {π | (ArtinGalois.PW.base T).rank π ≤ R ∧ (ArtinGalois.PW.base T).cond π ≤ Q}.Finite

end ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean
