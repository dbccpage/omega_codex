import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FactorizationPieces
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.WeightExpansionGrouping
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section data
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (j : ℤ)
def ell (e₂ : ℝ) (z : W.Pt i) : B.P → ℂ := fun p => W.x i p z.2 - β W c i e₂ p z
def TruncatedThetaExponent (e₂ s : ℝ) (z : W.Pt i) (u : ℂ) (t : LineParameters h) : ℂ :=
  ∑' p, part 0 s (Θφ W i u t + Θψ W i ψ u t) p * ell W c i e₂ z p -
    pr (part 0 s (Θφ W i u t + Θψ W i ψ u t)) (part 0 s (Θφ W i u t + Θψ W i ψ u t)) / 2
def TruncatedThetaExponential (e₂ s : ℝ) (z : W.Pt i) (u : ℂ) (t : LineParameters h) : ℂ := exp (TruncatedThetaExponent W c i ψ e₂ s z u t)
def TruncatedPhiExponent (e₂ s : ℝ) (z : W.Pt i) (w : ℂ) : ℂ :=
  ∑' p, part 0 s (sh W.φ w) p * ell W c i e₂ z p - pr (part 0 s (sh W.φ w)) (part 0 s (sh W.φ w)) / 2
def WeightTimesExponential (e₂ e₄ s : ℝ) (z : W.Pt i) (u : ℂ) (t : LineParameters h) : ℂ :=
  ((if vdm then (Matrix.vandermonde fun a => exp (lz W i t a)).det else 1) * ∏ a, exp (j * lz W i t a)) *
    D W.φ (az W ψ (lz W i t)) * ((W.T i ^ e₄ : ℝ) : ℂ) ^ lα W i t * TruncatedThetaExponential W c i ψ e₂ s z u t
def RemainingWeight₂ (e₂ e₄ s : ℝ) (z : W.Pt i) (u : ℂ) (t : LineParameters h) : ℂ :=
  ((if vdm then (Matrix.vandermonde fun a => exp (lz W i t a)).det else 1) * ∏ a, exp (j * lz W i t a)) *
    D W.φ (az W ψ (lz W i t)) * ((W.T i ^ e₄ : ℝ) : ℂ) ^ lα W i t *
      exp (TruncatedThetaExponent W c i ψ e₂ s z u t - TruncatedPhiExponent W c i e₂ s z (u + lυ W i u t))
end data

def Rep : Prop := Order fun B c Y n₀ r e₂ _ e₄ W => ∃ C' : ℝ, W.EventuallyWithUniformConstant fun i K => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ z : W.Pt i, ∃ (S : Finset ℝ) (R : ℝ → ℂ),
    (∀ ρ ∈ S, -(2 * aa B + 5 / 2) * lX W i ≤ ρ ∧ ρ ≤ -(aa B + 1 / 2) * lX W i) ∧ ∑ ρ ∈ S, ‖R ρ‖ ≤ K * W.X i ^ C' ∧
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ u : ℂ, u.re = σ W →
      ∃ (N : Type) (_ : Countable N) (cf : N → ℂ) (ν a : N → ℝ) (m : N → Fin (hh B n₀) → ℝ),
        Summable (fun n => ‖cf n‖ * Real.exp (-(ν n * (W.ι i - u.re)) - ∑ k, m n k * (2 * W.ι i) - a n * W.ι i)) ∧
        (∀ t : LineParameters (hh B n₀), WeightTimesExponential W c i vdm ψ j e₂ e₄ s z u t =
          ∑' n, cf n * exp (-((ν n : ℂ) * lυ W i u t) - ∑ k, (m n k : ℂ) * lz W i t k - (a n : ℂ) * lα W i t)) ∧
        ∀ ζ : ℝ → ℂ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → (∀ ν, Real.log s - A₁ B * lX W i < ν → ζ ν = 0) →
          ∑' n, cf n * ζ (ν n) * (∏ k, η k (m n k)) * (η₀ (a n) : ℂ) =
            ∑ ρ ∈ S, R ρ * exp (-(ρ * u)) * act W i (fun ν => ζ (ν + ρ)) (V0 W c i e₂) u z
def WeightExpansionReduction : Prop := MeanValueTheory.BasicEstimatesConjunction → Rep

def RestRep : Prop := Order fun B c Y n₀ r e₂ _ e₄ W => ∃ C' : ℝ, W.EventuallyWithUniformConstant fun i K => ∀ vdm ψ η j,
  Adm W i Y n₀ r vdm ψ η j → ∀ z : W.Pt i, ∃ (S : Finset ℝ) (R : ℝ → ℂ),
    (∀ ρ ∈ S, -(2 * aa B + 5 / 2) * lX W i ≤ ρ ∧ ρ ≤ -(aa B + 1 / 2) * lX W i) ∧ ∑ ρ ∈ S, ‖R ρ‖ ≤ K * W.X i ^ C' ∧
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∃ (N : Type) (_ : Countable N) (cr : N → ℂ) (ρ a : N → ℝ) (m : N → Fin (hh B n₀) → ℝ),
      Summable (fun n => ‖cr n‖ * Real.exp (-(ρ n * W.ι i) - ∑ k, m n k * (2 * W.ι i) - a n * W.ι i)) ∧
      (∀ (u : ℂ) (t : LineParameters (hh B n₀)), RemainingWeight₂ W c i vdm ψ j e₂ e₄ s z u t =
        ∑' n, cr n * exp (-((ρ n : ℂ) * (u + lυ W i u t)) - ∑ k, (m n k : ℂ) * lz W i t k - (a n : ℂ) * lα W i t)) ∧
      ∃ Sv : Finset N, (∀ n, (∏ k, η k (m n k)) * (η₀ (a n) : ℂ) ≠ 0 → n ∈ Sv) ∧ (∀ n ∈ Sv, ρ n ∈ S) ∧
        ∀ ρ₀ ∈ S, R ρ₀ = ∑ n ∈ Sv with ρ n = ρ₀, cr n * (∏ k, η k (m n k)) * (η₀ (a n) : ℂ)
def RestRepN : Prop := MeanValueTheory.BasicEstimatesConjunction → RestRep
end ArtinGalois.WeightExpansionGrouping
