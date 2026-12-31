import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.ContourRegion
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.BadPairingLineShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

def Moves {h : ℕ} (a b Bd C : ℝ) (p p' : ℂ[X]) (F : (Fin h → ℂ) → (Fin h → ℂ) → ℂ) : Prop :=
  ∃ G : Finset (Fin h) → Finset (Fin h) → (Fin h → ℂ) → (Fin h → ℂ) → ℂ, ∀ A A',
    ContinuousOn (fun z : (Fin h → ℂ) × (Fin h → ℂ) => G A A' z.1 z.2) (StripLineRegion A a b ×ˢ StripLineRegion A' a b) ∧
    (∀ z ∈ StripLineRegion A a b, ∀ z' ∈ StripLineRegion A' a b,
      ‖G A A' z z'‖ ≤ Bd * (∏ k, (1 + ‖z k‖) ^ C) * ∏ k, (1 + ‖z' k‖) ^ C) ∧
    (∀ z ∈ StripLineRegion A a b, ∀ z' ∈ StripLineRegion A' a b,
      (∀ k ∈ A, DifferentiableOn ℂ (fun w => G A A' (Function.update z k w) z') {w | a < w.re ∧ w.re < b}) ∧
      ∀ k ∈ A', DifferentiableOn ℂ (fun w => G A A' z (Function.update z' k w)) {w | a < w.re ∧ w.re < b}) ∧
    (∀ z z' : Fin h → ℂ, (∀ k, (z k).re = b) → (∀ k, (z' k).re = b) →
      G A ∅ z z' = F z z' * ∏ k ∈ A, p.eval (exp (z k))) ∧
    ∀ z ∈ StripLineRegion A a b, ∀ z' : Fin h → ℂ, (∀ k, (z' k).re = b) →
      G A A' z z' = G A ∅ z z' * ∏ k ∈ A', p'.eval (exp (z' k))

def BadPair : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B) (Y : Set (Option B.Form)) (p : ℂ[X]) (γ C : ℝ), W.Ax c →
  IsFormClass₂ B c.R Y → 0 < γ → (∀ S, ClearsS S p γ C Y (BoundedRankForms B c.R)) → ∃ K : ℝ, ∀ ψ ∈ Y, ∀ π : B.Form, B.rank π ≤ c.R →
    ∃ G₁ G₂ : ℂ → ℂ, AnalyticOnNhd ℂ G₁ {v | -γ ≤ v.re ∧ v.re ≤ 1} ∧ AnalyticOnNhd ℂ G₂ {v | -γ ≤ v.re ∧ v.re ≤ 1} ∧
    (∀ v : ℂ, -γ ≤ v.re → v.re ≤ 1 →
      ‖G₁ v‖ ≤ K * (cd B ψ * B.cond π * (1 + ‖v‖)) ^ C ∧ ‖G₂ v‖ ≤ K * (cd B ψ * B.cond π * (1 + ‖v‖)) ^ C) ∧
    ∀ v : ℂ, 0 < v.re → v.re ≤ 1 →
      G₁ v = p.eval (exp v) * D (sh (off W.S (dt B ψ)) v) (W.dat (B.star π)) ∧
      G₂ v = (p.map (starRingEnd ℂ)).eval (exp v) * D (sh (st (off W.S (dt B ψ))) v) (W.dat (B.star π))

section joint
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)
def ReducedBracket₂ (y' e₂ e₃ : ℝ) (u u' : ℂ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ) (k k' : ℕ) (t : LineParameters h × LineParameters h) : ℂ :=
  let F := f * CoefficientwiseIntegralClaims.bb W c i y' e₂ u t.1 ^ k * star (CoefficientwiseIntegralClaims.bb W c i y' e₂ u' t.2) ^ k'
  let a := CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1
  let a' := st (CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2)
  D W.φ (az W ψ (CoefficientwiseIntegralClaims.lz W i y' t.1)) * conj (D W.φ (az W ψ (CoefficientwiseIntegralClaims.lz W i y' t.2))) *
    (CoefficientwiseIntegralClaims.FlatPairing W i ψ y' e₃ u u' t.1 t.2 * D (a + a') Θ₀ * W.mean i F (Θ₀ + (a + a')) - D a Θ₀ * W.mean i F (Θ₀ + a) -
      D a' Θ₀ * W.mean i F (Θ₀ + a') + W.mean i F Θ₀)
end joint

def Joint : Prop := ∀ (B : Base) (c : Consts) (Y : Set (Option B.Form)) (p : ℂ[X]), 2 * A₁ B / ε₁ B + 1 ≤ c.A →
  IsFormClass₂ B c.R Y → Clears p Y (BoundedRankForms B c.R) → ∃ y₀ : ℝ, 0 < y₀ ∧ y₀ ≤ c.y ∧ ∃ f₂ : ℝ, ∀ e₂ ≥ f₂, ∃ f₃ : ℝ, ∀ e₃ ≥ f₃,
  ∃ f₄ : ℝ, ∀ e₄ ≥ f₄, ∃ (r N₀ : ℕ) (C : ℝ), 0 ≤ C ∧ C + 2 ≤ r ∧ ∀ W : TowerWithFamilies B, N₀ ≤ W.N → W.Ax c → W.EventuallyWithUniformConstant fun i K =>
    ∀ vdm ψ η j, Adm W i Y p.natDegree r vdm ψ η j → ∀ (u u' : ℂ) (y' : ℝ) (f : W.Pt i → ℂ) (cf : List (Ptc B))
      (k k' : ℕ) (υ₁ α₁ υ₂ α₂ : ℝ), u.re = σ W → u'.re = σ W → |u.im| ≤ 3 * W.T i → |u'.im| ≤ 3 * W.T i →
    0 ≤ y' → y' ≤ y₀ → f ∈ W.Len i ((W.T i ^ e₃) ^ 4) → W.nrm i 2 f ≤ 1 → k ≤ 2 * c.A → k' ≤ 2 * c.A →
    cf.length ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = y' ∧ |ξ.2.im| ≤ 3 * W.H c i) →
    ∃ p₁ p₂ : ℂ[X], p₁.Monic ∧ p₁.natDegree = cf.length * p.natDegree ∧ p₂.Monic ∧
      p₂.natDegree = cf.length * p.natDegree ∧
      Moves (2 * W.ι i) (2 * y' + 2 * W.ι i) (K * W.T i ^ C * ((1 + |υ₁|) * (1 + |υ₂|)) ^ C) C p₁ p₂
        (fun z z' => ReducedBracket₂ W c i ψ y' e₂ e₃ u u' f (W.J cf) k k'
          ((υ₁, fun a => (z a).im, α₁), (υ₂, fun a => -(z' a).im, α₂)))

def JointN : Prop := MeanValueTheory.BasicEstimatesConjunction → LabelledConfigurationBounds.BiasLengthSymmetrySize₂ → BadPair → Joint
def ConfigBoundOfTwoBlockShift : Prop := TwoBlockContourShift → Joint → CoefficientwiseIntegralClaims.FlatImpliesFirstMeanFormula

end ArtinGalois.BadPairingLineShift
