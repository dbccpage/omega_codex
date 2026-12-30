import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.FactorConvergenceClaims
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)
def MembersInStrip (x : ℝ) (ξ : KindPoint B) : Prop := ∀ a ∈ kindPointMembers ξ, W.Pool c i a.1 ∧ |a.2.re| ≤ x
def IntegrandFactorsEntire : Prop := MeanValueTheory.BasicEstimatesConjunction → ∀ (B : Base) (W : TowerWithFamilies B), B.toPlaces.HasBoundedNormMultiplicity → ∀ (Y : ℝ) (κ κ₁ : Kind B), 0 < Y →
  Differentiable ℂ (fun v : ℂ × ℂ × ℂ => regularPairFactor W Y v.1 (κ, v.2.1) (κ₁, v.2.2)) ∧ ∀ a : B.P → ℂ, (Function.support a).Finite →
    Differentiable ℂ (fun v : ℂ × ℂ => srcReg W Y a v.1 (κ, v.2)) ∧ Differentiable ℂ (fun v : ℂ × ℂ => src W a v.1 (κ, v.2)) ∧
    Differentiable ℂ fun v : ℂ × ℂ => pr a (sh (chG W (κ, v.2)) v.1)
def InteractionAbsolutelyConvergent : Prop := MeanValueTheory.BasicEstimatesConjunction → ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c →
  (∀ i (κ κ₁ : Kind B), DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
    {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧ |a.2.re| + |b.2.re| < v.1.re}) ∧
  W.EventuallyUpToEpsilonPower fun i K => ∀ (γ : ℂ) ξ ξ₁ x x₁, MembersInStrip W c i x ξ → MembersInStrip W c i x₁ ξ₁ → x + x₁ + W.ι i / 2 ≤ γ.re →
    pfG W γ ξ ξ₁ = D (sh (chG W ξ) γ) (chG W ξ₁) ∧ ‖pfG W γ ξ ξ₁‖ ≤ K
def CommonShiftFactors : Prop := MeanValueTheory.BasicEstimatesConjunction → MeanValueIntermediateSteps.ChoiceEx → A6.ContourWeightEstimate → ∀ c : Consts, ∃ C' : ℝ, ∀ (B : Base) (W : TowerWithFamilies B), W.Ax c →
  W.EventuallyWithUniformConstant fun i K => ∀ M, Choice W c i M → ∀ ξ, OnC W c i M ξ → let St : Set ℂ := {w | -W.ι i / 2 < w.re ∧ w.re < 3 / 2 * c.y}
    DifferentiableOn ℂ (fun w => wt W c i (ξ.1, ξ.2 + w)) St ∧
    (∀ w : ℂ, 0 ≤ w.re → w.re ≤ c.y → (∀ a ∈ kindPointMembers (ξ.1, ξ.2 + w), |a.2.im| ≤ 3 * W.H c i) →
      ‖wt W c i (ξ.1, ξ.2 + w)‖ ≤ K * W.T i ^ C' * W.X i ^ (-(kindRank ξ.1 : ℝ) * w.re) ∧
      ((∃ a ∈ kindPointMembers (ξ.1, ξ.2 + w), 5 / 2 * W.H c i ≤ |a.2.im|) →
        ‖wt W c i (ξ.1, ξ.2 + w)‖ ≤ K * W.T i ^ C' * Real.exp (-(W.H c i) ^ 2 / 4))) ∧
    ∀ ξ₁, OnC W c i M ξ₁ → DifferentiableOn ℂ (fun w => pfG W 0 (ξ.1, ξ.2 + w) (ξ₁.1, ξ₁.2 + w)) St ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ c.y → |w.im| ≤ 13 * W.H c i → ‖pfG W 0 (ξ.1, ξ.2 + w) (ξ₁.1, ξ₁.2 + w)‖ ≤ K * W.T i ^ C'
def LegSizeBounds : Prop := MeanValueTheory.BasicEstimatesConjunction → ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ nB : ℕ,
  (W.EventuallyUpToEpsilonPower fun i K => ∀ a, Tame W c i nB a → (∀ p, W.X i ^ c.A < nm p → a p = 0) → ∀ (α : ℂ) ξ x, MembersInStrip W c i x ξ →
    (x ≤ α.re + 2 * W.ι i → ‖pr a (sh (chG W ξ) α)‖ ≤ K ∧ ‖src W a α ξ‖ ≤ K) ∧
    ∀ y ≥ (0 : ℝ), x ≤ α.re + 2 * W.ι i + y → (∀ p, W.X i ^ (1 / 2 : ℝ) < nm p → a p = 0) →
      ‖pr a (sh (chG W ξ) α)‖ ≤ K * W.X i ^ (y / 2)) ∧
  ∃ M₀ : ℝ, ∀ i (m : ℕ) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) a, m ≤ c.R → Tame W c i nB a →
    (∀ k, ∃ x, MembersInStrip W c i x (ξ k) ∧ x ≤ (α k).re + c.ϑ / 2) →
    ∀ p, ‖(a + ∑ k, sh (chG W (ξ k)) (α k)) p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2)
def IntegrandMeasurableOnContours : Prop := MeanValueTheory.BasicEstimatesConjunction → MeanValueIntermediateSteps.ChoiceEx → IntegrandFactorsEntire → ∀ c : Consts, ∃ C' : ℝ, ∀ (B : Base) (W : TowerWithFamilies B), W.Ax c →
  W.EventuallyWithUniformConstant fun i K => ∀ M, Choice W c i M → {κ | IsAdmissibleKind W c i M κ}.Finite ∧ ({κ | IsAdmissibleKind W c i M κ}.ncard : ℝ) ≤ K * W.T i ^ C' ∧
    (∀ ξ, OnC W c i M ξ → MembersInStrip W c i (3 / 2 * W.ι i) ξ ∧ 1 ≤ kindRank ξ.1 ∧ ∀ a ∈ kindPointMembers ξ, W.ι i ≤ a.2.re ∧ |a.2.im| ≤ 3 * W.H c i) ∧
    ∀ (nB : ℕ) (e₁ : ℝ) (m r n : ℕ) a₀ (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n) (κ : Fin m → Kind B)
      (ρ x : Fin m → ℝ), m ≤ c.R → Legs W c i nB e₁ a₀ (List.ofFn med) lg → (∀ a, IsAdmissibleKind W c i M (κ a)) →
      (∀ a, -c.y ≤ ρ a ∧ 0 ≤ x a ∧ x a ≤ c.y) → Measurable fun v : (Fin m → ℝ) × (Fin m → ℝ) =>
        diagramIntegrand W c i e₁ a₀ med lg d (fun a => (κ a, (pt W i M (κ a) (v.2 a)).2 + x a)) fun a => (ρ a : ℂ) + v.1 a * I
def FMeasN : Prop := IntegrandMeasurableOnContours
def Shear : Prop := ∀ (m : ℕ) (A : Finset (Fin m)) (lo hi : Fin m → ℝ) (F : (Fin m → ℂ) → ℂ) (y b : ℝ), 0 ≤ y → 0 ≤ b → A.Nonempty →
  let P : (Fin m → ℝ) → ℂ → Fin m → ℂ := fun t w a => (t a : ℂ) * I + if a ∈ A then w else 0
  let box := Set.univ.pi fun a => Set.Icc (lo a) (hi a)
  (∀ x ∈ ({0, y} : Set ℝ), IntegrableOn (fun t => F (P t x)) box) →
  (∀ t, ∃ U : Set ℂ, IsOpen U ∧ (∀ w : ℂ, 0 ≤ w.re → w.re ≤ y → w ∈ U) ∧ DifferentiableOn ℂ (fun w => F (P t w)) U) →
  (∀ t ∈ box, (∃ a ∈ A, t a = lo a ∨ t a = hi a) → ∀ x, 0 ≤ x → x ≤ y → ‖F (P t x)‖ ≤ b) →
  ‖(∫ t in box, F (P t 0)) - ∫ t in box, F (P t y)‖ ≤ 2 * y * b * ∏ a, (1 + 2 * |hi a - lo a|) ^ 2
end ArtinGalois.FactorConvergenceClaims
