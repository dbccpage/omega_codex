import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.CoefficientwiseIntegralClaims
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)
def coefficientwiseIntegral {P : Places} {X U : Type} [MeasurableSpace U] (Φ : MvPowerSeries P.P (X → ℂ)) (m : Measure U) (G : U → ℂ)
    (a : U → P.P → ℂ) : X → ℂ := ∑ᶠ μ : P.P →₀ ℕ, (∫ u, G u * mono (a u) μ ∂m) • MvPowerSeries.coeff μ Φ
def Fam {P : Places} {U : Type} [MeasurableSpace U] (m : Measure U) (G : U → ℂ) (a : U → P.P → ℂ) (L : ℝ) : Prop :=
  Integrable G m ∧ (∀ p, Measurable fun u => a u p) ∧ (∃ M, ∀ u p, ‖a u p‖ ≤ M) ∧
    ∀ μ, L < len μ → ∫ u, G u * mono (a u) μ ∂m = 0
def MeanInt : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), B.toPlaces.HasBoundedNormMultiplicity → W.A3 c → ∀ i (U : Type) [MeasurableSpace U]
  (m : Measure U) (G : U → ℂ) (a : U → B.P → ℂ) (Θ : B.P → ℂ) (w : B.P → ℝ) (L M l : ℝ), 1 ≤ l → Fam m G a L →
  (∀ u p, pl p ∈ W.S → a u p = 0) → (∀ u p, ‖a u p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
  Summable w → (∀ u p, ‖a u p * Θ (bar p)‖ ≤ w p) → ∀ f ∈ W.LenK i l,
    Integrable (fun u => G u * D (a u) Θ * W.placewiseMean i f (Θ + a u)) m ∧
    W.placewiseMean i (f * coefficientwiseIntegral (QuadraticExpSeries fun p g => W.x i p g) m G a) Θ = ∫ u, G u * D (a u) Θ * W.placewiseMean i f (Θ + a u) ∂m
def ProdInt : Prop := ∀ (P : Places), P.HasBoundedNormMultiplicity → ∀ (X U U' : Type) [MeasurableSpace U] [MeasurableSpace U'] (m : Measure U)
  (m' : Measure U') [SigmaFinite m] [SigmaFinite m'] (l : P.P → X → ℂ) (G : U → ℂ) (G' : U' → ℂ) (a : U → P.P → ℂ)
  (a' : U' → P.P → ℂ) (w : P.P → ℝ) (L L' : ℝ), 1 ≤ L → 1 ≤ L' → Fam m G a L → Fam m' G' a' L' → Summable w →
  (∀ u u' p, ‖a u p * a' u' (bar p)‖ ≤ w p) →
    Fam (m.prod m') (fun t => G t.1 * G' t.2 * D (a t.1) (a' t.2)) (fun t => a t.1 + a' t.2) (L * L') ∧
    coefficientwiseIntegral (QuadraticExpSeries l) m G a * coefficientwiseIntegral (QuadraticExpSeries l) m' G' a' =
      coefficientwiseIntegral (QuadraticExpSeries l) (m.prod m') (fun t => G t.1 * G' t.2 * D (a t.1) (a' t.2)) fun t => a t.1 + a' t.2
section lines
variable (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (y' : ℝ)
def lυ (u : ℂ) (t : LineParameters h) : ℂ := (y' + W.ι i - u.re : ℝ) + t.1 * I
def lz (t : LineParameters h) : Fin h → ℂ := fun a => (2 * y' + 2 * W.ι i : ℝ) + t.2.1 a * I
def lα (t : LineParameters h) : ℂ := (3 * y' + W.ι i : ℝ) + t.2.2 * I
def ParametricLineWeight (e₄ : ℝ) (u : ℂ) (t : LineParameters h) : ℂ := ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * hat (ηlo W i) (lυ W i y' u t) *
  kz vdm η j (lz W i y' t) * D W.φ (az W ψ (lz W i y' t)) * ((W.T i ^ e₄ : ℝ) : ℂ) ^ lα W i y' t * kk (lα W i y' t)
def Θφ (u : ℂ) (t : LineParameters h) : B.P → ℂ := sh W.φ (u + lυ W i y' u t) - sh (sh W.φ (u + lυ W i y' u t)) (lα W i y' t)
def Θψ (u : ℂ) (t : LineParameters h) : B.P → ℂ :=
  sh (az W ψ (lz W i y' t)) (-(u + lυ W i y' u t)) - sh (sh (az W ψ (lz W i y' t)) (-(u + lυ W i y' u t))) (lα W i y' t)
def Θ (u : ℂ) (t : LineParameters h) : B.P → ℂ := Θφ W i y' u t + Θψ W i ψ y' u t
def FlatPairing (e₃ : ℝ) (u u' : ℂ) (t t' : LineParameters h) : ℂ :=
  numReg (Θφ W i y' u t) (st (Θφ W i y' u' t')) (W.T i ^ e₃) * numReg (Θφ W i y' u t) (st (Θψ W i ψ y' u' t')) (W.T i ^ e₃) *
  numReg (Θψ W i ψ y' u t) (st (Θφ W i y' u' t')) (W.T i ^ e₃) * numReg (Θψ W i ψ y' u t) (st (Θψ W i ψ y' u' t')) (W.T i ^ e₃)
def bb (e₂ : ℝ) (u : ℂ) (t : LineParameters h) : W.Pt i → ℂ := bias W c i e₂ (sh (part 0 (W.X i ^ c.A) W.φ) (u + lυ W i y' u t))
def flatBracketTerm (e₂ e₃ e₄ : ℝ) (u u' : ℂ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ) (k k' : ℕ) (t : LineParameters h × LineParameters h) : ℂ :=
  let F := f * bb W c i y' e₂ u t.1 ^ k * star (bb W c i y' e₂ u' t.2) ^ k'
  let a := Θ W i ψ y' u t.1
  let a' := st (Θ W i ψ y' u' t.2)
  ParametricLineWeight W i vdm ψ η j y' e₄ u t.1 * conj (ParametricLineWeight W i vdm ψ η j y' e₄ u' t.2) *
    (FlatPairing W i ψ y' e₃ u u' t.1 t.2 * D (a + a') Θ₀ * W.mean i F (Θ₀ + (a + a')) - D a Θ₀ * W.mean i F (Θ₀ + a) -
      D a' Θ₀ * W.mean i F (Θ₀ + a') + W.mean i F Θ₀)
end lines
def FlatRep : Prop := Order fun B c Y n₀ r e₂ e₃ e₄ W => W.EventuallyWithUniformConstant fun i _ => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (u u' : ℂ) (y' l M : ℝ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ), u.re = σ W → u'.re = σ W → 0 ≤ y' → y' ≤ c.y → 1 ≤ l →
    f ∈ W.Len i l → (∀ p, ‖Θ₀ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → Summable (fun p => ‖sh Θ₀ (y' + W.ι i / 2 : ℝ) p‖ ^ 2) →
    (∀ k k', Integrable (flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k')) ∧
    W.mean i (fun z => f z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z) Θ₀ =
      ∑ k ∈ Finset.range (2 * c.A + 1), ∑ k' ∈ Finset.range (2 * c.A + 1),
        (-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) * ∫ t, flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' t
def MeanIntN : Prop := MeanValueTheory.BasicEstimatesConjunction → MeanInt
def ProdIntN : Prop := MeanValueTheory.BasicEstimatesConjunction → ProdInt
def FlatRepN : Prop := MeanValueTheory.BasicEstimatesConjunction → LabelledConfigurationBounds.BiasLengthSymmetrySize₂ → MeanInt → ProdInt → FlatRep
def FlatImpliesFirstMeanFormula : Prop := FlatRep → MeanValueTheory.NonemptyConfigurationReduction
def FlatImpliesSecondMeanFormula : Prop := FlatRep → MeanValueTheory.EmptyConfigurationReduction
end ArtinGalois.CoefficientwiseIntegralClaims
