import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.ContinuationHypothesis
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.BlockClearingSplit
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift

def strip (a b : ℝ) : Set ℂ := {w | a < w.re ∧ w.re < b}

def Good {h : ℕ} (a b Bd C : ℝ) (H : (Fin h → ℂ) → (Fin h → ℂ) → ℂ) : Prop :=
  ContinuousOn (fun z : (Fin h → ℂ) × (Fin h → ℂ) => H z.1 z.2) (StripLineRegion Finset.univ a b ×ˢ StripLineRegion Finset.univ a b) ∧
  ∀ z ∈ StripLineRegion Finset.univ a b, ∀ z' ∈ StripLineRegion Finset.univ a b,
    ‖H z z'‖ ≤ Bd * (∏ k, (1 + ‖z k‖) ^ C) * ∏ k, (1 + ‖z' k‖) ^ C ∧
    ∀ k, DifferentiableOn ℂ (fun w => H (Function.update z k w) z') (strip a b) ∧
      DifferentiableOn ℂ (fun w => H z (Function.update z' k w)) (strip a b)

def PolesClearedBy {h : ℕ} (a b Bd C : ℝ) (P : ℂ[X]) (X : (Fin h → ℂ) → ℂ) : Prop :=
  (∀ w : ℂ, w.re ≤ b → ‖P.eval (exp w)‖ ≤ Bd) ∧
  ∀ A : Finset (Fin h), ∃ Xh : (Fin h → ℂ) → ℂ, ContinuousOn Xh (StripLineRegion A a b) ∧
    (∀ z ∈ StripLineRegion A a b, ‖Xh z‖ ≤ Bd * ∏ k, (1 + ‖z k‖) ^ C) ∧
    (∀ z ∈ StripLineRegion A a b, ∀ k ∈ A, DifferentiableOn ℂ (fun w => Xh (Function.update z k w)) (strip a b)) ∧
    ∀ z : Fin h → ℂ, (∀ k, (z k).re = b) → Xh z = X z * ∏ k ∈ A, P.eval (exp (z k))

section
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)
def tz (υ α : ℝ) (z : Fin h → ℂ) : LineParameters h := (υ, fun a => (z a).im, α)
def tz' (υ α : ℝ) (z : Fin h → ℂ) : LineParameters h := (υ, fun a => -(z a).im, α)

def Std (Y : Set (Option B.Form)) (y₀ e₃ : ℝ) (u u' : ℂ) (y' : ℝ) (f : W.Pt i → ℂ) (cf : List (Ptc B))
    (k k' : ℕ) : Prop :=
  (∀ a, ψ a ∈ Y ∧ cd B (ψ a) ≤ W.T i) ∧ u.re = σ W ∧ u'.re = σ W ∧ |u.im| ≤ 3 * W.T i ∧ |u'.im| ≤ 3 * W.T i ∧
  0 ≤ y' ∧ y' ≤ y₀ ∧ f ∈ W.Len i ((W.T i ^ e₃) ^ 4) ∧ W.nrm i 2 f ≤ 1 ∧ k ≤ 2 * c.A ∧ k' ≤ 2 * c.A ∧
  cf.length ≤ c.R ∧ ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = y' ∧ |ξ.2.im| ≤ 3 * W.H c i

def Phi (y' υ₁ α₁ υ₂ α₂ : ℝ) (z z' : Fin h → ℂ) : ℂ :=
  D W.φ (az W ψ (CoefficientwiseIntegralClaims.lz W i y' (tz υ₁ α₁ z))) * conj (D W.φ (az W ψ (CoefficientwiseIntegralClaims.lz W i y' (tz' υ₂ α₂ z'))))
def Flat (y' e₃ : ℝ) (u u' : ℂ) (υ₁ α₁ υ₂ α₂ : ℝ) (z z' : Fin h → ℂ) : ℂ :=
  CoefficientwiseIntegralClaims.FlatPairing W i ψ y' e₃ u u' (tz υ₁ α₁ z) (tz' υ₂ α₂ z')
def PowerWeightedFunction (y' e₂ : ℝ) (u u' : ℂ) (f : W.Pt i → ℂ) (k k' : ℕ) (υ₁ α₁ υ₂ α₂ : ℝ) (z z' : Fin h → ℂ) : W.Pt i → ℂ :=
  f * CoefficientwiseIntegralClaims.bb W c i y' e₂ u (tz υ₁ α₁ z) ^ k * star (CoefficientwiseIntegralClaims.bb W c i y' e₂ u' (tz' υ₂ α₂ z')) ^ k'
def aZ (y' : ℝ) (u : ℂ) (υ α : ℝ) (z : Fin h → ℂ) : B.P → ℂ := CoefficientwiseIntegralClaims.Θ W i ψ y' u (tz υ α z)
def starThetaCoefficients (y' : ℝ) (u' : ℂ) (υ α : ℝ) (z' : Fin h → ℂ) : B.P → ℂ := st (CoefficientwiseIntegralClaims.Θ W i ψ y' u' (tz' υ α z'))
end

abbrev Piece : Type 1 := ∀ {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ}, (Fin h → Option B.Form) →
  ℝ → ℝ → ℝ → ℂ → ℂ → (W.Pt i → ℂ) → List (Ptc B) → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → (Fin h → ℂ) → (Fin h → ℂ) → ℂ

def pPhi : Piece := fun W _ i _ ψ _ _ y' _ _ _ _ _ _ υ₁ α₁ υ₂ α₂ z z' => Phi W i ψ y' υ₁ α₁ υ₂ α₂ z z'
def pFlat : Piece := fun W _ i _ ψ _ e₃ y' u u' _ _ _ _ υ₁ α₁ υ₂ α₂ z z' => Flat W i ψ y' e₃ u u' υ₁ α₁ υ₂ α₂ z z'
def fourMeansPiece : Piece := fun W c i _ ψ e₂ _ y' u u' f cf k k' υ₁ α₁ υ₂ α₂ z z' =>
  W.mean i (PowerWeightedFunction W c i y' e₂ u u' f k k' υ₁ α₁ υ₂ α₂ z z') (W.J cf + (aZ W i ψ y' u υ₁ α₁ z + starThetaCoefficients W i ψ y' u' υ₂ α₂ z'))
def pM1 : Piece := fun W c i _ ψ e₂ _ y' u u' f cf k k' υ₁ α₁ υ₂ α₂ z z' =>
  W.mean i (PowerWeightedFunction W c i y' e₂ u u' f k k' υ₁ α₁ υ₂ α₂ z z') (W.J cf + aZ W i ψ y' u υ₁ α₁ z)
def powerWeightedMeanPiece : Piece := fun W c i _ ψ e₂ _ y' u u' f cf k k' υ₁ α₁ υ₂ α₂ z z' =>
  W.mean i (PowerWeightedFunction W c i y' e₂ u u' f k k' υ₁ α₁ υ₂ α₂ z z') (W.J cf + starThetaCoefficients W i ψ y' u' υ₂ α₂ z')
def pM0 : Piece := fun W c i _ _ e₂ _ y' u u' f cf k k' υ₁ α₁ υ₂ α₂ z z' =>
  W.mean i (PowerWeightedFunction W c i y' e₂ u u' f k k' υ₁ α₁ υ₂ α₂ z z') (W.J cf)

def ContinuesWithoutClearing (Pc : Piece) : Prop :=
  ∀ (B : Base) (c : Consts) (Y : Set (Option B.Form)) (p : ℂ[X]), 2 * A₁ B / ε₁ B + 1 ≤ c.A → IsFormClass₂ B c.R Y →
  Clears p Y (BoundedRankForms B c.R) → ∀ (h : ℕ) (e₂ e₃ : ℝ), 0 ≤ e₂ → 0 ≤ e₃ → ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TowerWithFamilies B, W.Ax c →
  W.EventuallyWithUniformConstant fun i K => ∀ (ψ : Fin h → Option B.Form) (u u' : ℂ) (y' : ℝ) (f : W.Pt i → ℂ) (cf : List (Ptc B))
    (k k' : ℕ) (υ₁ α₁ υ₂ α₂ : ℝ), Std W c i ψ Y c.y e₃ u u' y' f cf k k' →
    ∃ H : (Fin h → ℂ) → (Fin h → ℂ) → ℂ,
      Good (2 * W.ι i) (2 * y' + 2 * W.ι i) (K * W.T i ^ C * ((1 + |υ₁|) * (1 + |υ₂|)) ^ C) C H ∧
      ∀ z z' : Fin h → ℂ, (∀ a, (z a).re = 2 * y' + 2 * W.ι i) → (∀ a, (z' a).re = 2 * y' + 2 * W.ι i) →
        H z z' = Pc W c i ψ e₂ e₃ y' u u' f cf k k' υ₁ α₁ υ₂ α₂ z z'

def BlockClearingHypotheses {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)
    (Y : Set (Option B.Form)) (y₀ : ℝ) (u : ℂ) (y' : ℝ) (cf : List (Ptc B)) : Prop :=
  (∀ a, ψ a ∈ Y ∧ cd B (ψ a) ≤ W.T i) ∧ u.re = σ W ∧ |u.im| ≤ 3 * W.T i ∧ 0 ≤ y' ∧ y' ≤ y₀ ∧
  cf.length ≤ c.R ∧ ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = y' ∧ |ξ.2.im| ≤ 3 * W.H c i

def ClearingInBlock (first : Bool) : Prop :=
  ∀ (B : Base) (c : Consts) (Y : Set (Option B.Form)) (p : ℂ[X]), 2 * A₁ B / ε₁ B + 1 ≤ c.A → IsFormClass₂ B c.R Y →
  Clears p Y (BoundedRankForms B c.R) → ∃ y₀ : ℝ, 0 < y₀ ∧ y₀ ≤ c.y ∧ ∀ h : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TowerWithFamilies B, W.Ax c →
  W.EventuallyWithUniformConstant fun i K => ∀ (ψ : Fin h → Option B.Form) (u : ℂ) (y' : ℝ) (cf : List (Ptc B)) (υ α : ℝ),
    BlockClearingHypotheses W c i ψ Y y₀ u y' cf → ∃ P : ℂ[X], P.Monic ∧ P.natDegree = cf.length * p.natDegree ∧
      PolesClearedBy (2 * W.ι i) (2 * y' + 2 * W.ι i) (K * W.T i ^ C * (1 + |υ|) ^ C) C P
        (fun z => D (if first then aZ W i ψ y' u υ α z else starThetaCoefficients W i ψ y' u υ α z) (W.J cf))

def Split : Prop :=
  ∀ (B : Base) (c : Consts) (Y : Set (Option B.Form)) (p : ℂ[X]), 2 * A₁ B / ε₁ B + 1 ≤ c.A → IsFormClass₂ B c.R Y →
  Clears p Y (BoundedRankForms B c.R) → ∀ h : ℕ, ∀ W : TowerWithFamilies B, W.Ax c → W.EventuallyWithUniformConstant fun i _ =>
    ∀ (ψ : Fin h → Option B.Form) (u u' : ℂ) (y' : ℝ) (cf : List (Ptc B)) (υ₁ α₁ υ₂ α₂ : ℝ) (z z' : Fin h → ℂ),
    BlockClearingHypotheses W c i ψ Y c.y u y' cf → u'.re = σ W → |u'.im| ≤ 3 * W.T i →
    (∀ a, (z a).re = 2 * y' + 2 * W.ι i) → (∀ a, (z' a).re = 2 * y' + 2 * W.ι i) →
    D (aZ W i ψ y' u υ₁ α₁ z + starThetaCoefficients W i ψ y' u' υ₂ α₂ z') (W.J cf) =
      D (aZ W i ψ y' u υ₁ α₁ z) (W.J cf) * D (starThetaCoefficients W i ψ y' u' υ₂ α₂ z') (W.J cf)

def Hyps : Prop := MeanValueTheory.BasicEstimatesConjunction ∧ LabelledConfigurationBounds.BiasLengthSymmetrySize₂ ∧ BadPair
def PhiPieceContinues : Prop := Hyps → ContinuesWithoutClearing pPhi
def GFlatN : Prop := Hyps → ContinuesWithoutClearing pFlat
def GMeanN : Prop := Hyps → ContinuesWithoutClearing fourMeansPiece ∧ ContinuesWithoutClearing pM1 ∧ ContinuesWithoutClearing powerWeightedMeanPiece ∧ ContinuesWithoutClearing pM0
def ClearingInBothBlocks : Prop := Hyps → ClearingInBlock true ∧ ClearingInBlock false
def SplitN : Prop := Hyps → Split

def JointOfPieceContinuations : Prop := PhiPieceContinues → GFlatN → GMeanN → ClearingInBothBlocks → SplitN → ArtinGalois.BadPairingLineShift.JointN
end ArtinGalois.BlockClearingSplit
