import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Factorization
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CoefficientwiseIntegrals
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.SelectionFamilyTruncation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

def Select : Prop := ∀ (H r h : ℕ) (ζ : ℝ → ℂ) (η : Fin h → ℝ → ℂ) (cυ cα : ℝ) (cz : Fin h → ℝ) (N : Type) [Countable N]
  (cf : N → ℂ) (ν a : N → ℝ) (m : N → Fin h → ℝ), 2 ≤ r → ContDiff ℝ ∞ ζ → HasCompactSupport ζ → (∀ k, Test H r 1 (η k)) →
  (∀ k, 0 ≤ cz k ∧ cz k ≤ 1) → 0 < cα →
  Summable (fun n => ‖cf n‖ * Real.exp (-(ν n * cυ) - ∑ k, m n k * cz k - a n * cα)) →
  ∫ t : LineParameters h, hat ζ ((cυ : ℂ) + t.1 * I) * (∏ k, hat (η k) ((cz k : ℂ) + t.2.1 k * I)) * kk ((cα : ℂ) + t.2.2 * I) *
      ∑' n, cf n * exp (-((ν n : ℂ) * ((cυ : ℂ) + t.1 * I)) - ∑ k, (m n k : ℂ) * ((cz k : ℂ) + t.2.1 k * I) -
        (a n : ℂ) * ((cα : ℂ) + t.2.2 * I)) =
    (2 * Real.pi : ℂ) ^ (h + 2) * ∑' n, cf n * ζ (ν n) * (∏ k, η k (m n k)) * (η₀ (a n) : ℂ)

section lines
variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
def QGz (y' e₄ : ℝ) (ζ : ℝ → ℂ) (u : ℂ) (t : LineParameters h) : ℂ := ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * hat ζ (CoefficientwiseIntegralClaims.lυ W i y' u t) *
  kz vdm η j (CoefficientwiseIntegralClaims.lz W i y' t) * D W.φ (az W ψ (CoefficientwiseIntegralClaims.lz W i y' t)) * ((W.T i ^ e₄ : ℝ) : ℂ) ^ CoefficientwiseIntegralClaims.lα W i y' t *
    kk (CoefficientwiseIntegralClaims.lα W i y' t)
end lines

def WeightFamilyLengthBound : Prop := Order fun B c Y n₀ r _ _ e₄ W => W.EventuallyWithUniformConstant fun i _ => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (ζ : ℝ → ℂ) (M y' : ℝ) (u : ℂ), ContDiff ℝ ∞ ζ → HasCompactSupport ζ → (∀ ν, M < ν → ζ ν = 0) →
    u.re = σ W → 0 ≤ y' → y' ≤ c.y →
    CoefficientwiseIntegralClaims.Fam volume (QGz W i vdm ψ η j y' e₄ ζ u) (CoefficientwiseIntegralClaims.Θ W i ψ y' u) (Real.exp M * W.X i ^ (A₁ B))

def Trunc : Prop := ∀ (P : Places), P.HasBoundedNormMultiplicity → ∀ (U : Type) [MeasurableSpace U] (m : Measure U) (G : U → ℂ)
  (a : U → P.P → ℂ) (L s : ℝ) (l : P.P → ℂ), 1 ≤ L → L ≤ s → CoefficientwiseIntegralClaims.Fam m G a L →
  ∑ᶠ μ : P.P →₀ ℕ, (∫ u, G u * mono (a u) μ ∂m) * MvPowerSeries.coeff μ (QuadraticExpSeries l) =
    ∫ u, G u * exp (∑' p, part 0 s (a u) p * l p - pr (part 0 s (a u)) (part 0 s (a u)) / 2) ∂m

def TotalWeightIntegralIdentity : Prop := Order fun B c Y n₀ r _ _ e₄ W => W.EventuallyWithUniformConstant fun i _ => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (ζ : ℝ → ℂ) (y' : ℝ) (u : ℂ), ContDiff ℝ ∞ ζ → HasCompactSupport ζ → u.re = σ W → 0 ≤ y' → y' ≤ c.y →
    Integrable (QGz W i vdm ψ η j y' e₄ ζ u) ∧ ∫ t, QGz W i vdm ψ η j y' e₄ ζ u t = ζ 0 * ss W.S vdm _ ψ η j

def SelectN : Prop := Select
def WeightIntegralOfSelection : Prop := MeanValueTheory.BasicEstimatesConjunction → Select → TotalWeightIntegralIdentity
def WeightFamilyBoundClaim : Prop := MeanValueTheory.BasicEstimatesConjunction → WeightFamilyLengthBound
def TruncN : Prop := MeanValueTheory.BasicEstimatesConjunction → Trunc
def WeightFactorizationReduction : Prop := MeanValueTheory.BasicEstimatesConjunction → Select → WeightFamilyLengthBound → Trunc → N6b.QRn
end ArtinGalois.SelectionFamilyTruncation
