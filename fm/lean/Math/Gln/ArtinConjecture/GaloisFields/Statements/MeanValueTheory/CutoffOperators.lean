import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Bias
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Balance
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.HankelTransform
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace ArtinGalois.A9
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def σ : ℝ := δ₁ B / W.N
def lX : ℝ := Real.log (W.X i)
def ηP (x : ℝ) (ν : ℝ) : ℂ := (Real.smoothTransition (ν + 1) * η₀ (ν - x * lX W i) : ℝ)
def ηlo (ν : ℝ) : ℂ := (Real.smoothTransition (ν + (2 * aa B + 3) * lX W i + 1) * η₀ (ν - lX W i / 20) : ℝ)
def ηhi (ν : ℝ) : ℂ := (η₀ (ν - aa B * lX W i - 1) * (1 - η₀ (ν - lX W i / 20)) : ℝ)
def act (η : ℝ → ℂ) (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (u : ℂ) : W.Pt i → ℂ :=
  ∑ᶠ μ : B.P →₀ ℕ, (η (Real.log (len μ)) * mono (sh W.φ u) μ) • MvPowerSeries.coeff μ Φ
def op (η : ℝ → ℂ) (F : ℂ → ℂ) (u : ℂ) : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ θ : ℝ, F (u + θ * I) * hat η (θ * I)
def V0i (e₂ : ℝ) : MvPowerSeries B.P (W.Pt i → ℂ) :=
  powerSeriesExp (-(lin (fun p z => W.x i p z.2 - β W c i e₂ p z) - (1 / 2 : ℂ) • quad))
def BiasedQuadraticExpSeries (e₂ : ℝ) : MvPowerSeries B.P (W.Pt i → ℂ) :=
  powerSeriesExp (lin (fun p z => mu p / (Real.sqrt (deg p) : ℂ) + β W c i e₂ p z) + (1 / 2 : ℂ) • quad)
def CutoffExpSeriesValue (e₂ x : ℝ) (u : ℂ) : W.Pt i → ℂ := act W i (ηP W i x) (BiasedQuadraticExpSeries W c i e₂) u
section Q
variable (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
def az (z : Fin h → ℂ) : B.P → ℂ := ∑ a, sh (st (off W.S (dt B (ψ a)))) (z a)
def kz (z : Fin h → ℂ) : ℂ := (if vdm then (Matrix.vandermonde fun a => exp (z a)).det else 1) * ∏ a, hat (η a) (z a) * exp (j * z a)
abbrev LineParameters (h : ℕ) := ℝ × (Fin h → ℝ) × ℝ
def lυ (u : ℂ) (t : LineParameters h) : ℂ := (W.ι i - u.re : ℝ) + t.1 * I
def lz (t : LineParameters h) : Fin h → ℂ := fun a => (2 * W.ι i : ℝ) + t.2.1 a * I
def lα (t : LineParameters h) : ℂ := (W.ι i : ℝ) + t.2.2 * I
def KernelLineWeight (e₄ : ℝ) (ζ : ℝ → ℂ) (u : ℂ) (t : LineParameters h) : ℂ := ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * hat ζ (lυ W i u t) *
  kz vdm η j (lz W i t) * D W.φ (az W ψ (lz W i t)) * ((W.T i ^ e₄ : ℝ) : ℂ) ^ lα W i t * kk (lα W i t)
def Θφ (u : ℂ) (t : LineParameters h) : B.P → ℂ := sh W.φ (u + lυ W i u t) - sh (sh W.φ (u + lυ W i u t)) (lα W i t)
def Θψ (u : ℂ) (t : LineParameters h) : B.P → ℂ :=
  sh (az W ψ (lz W i t)) (-(u + lυ W i u t)) - sh (sh (az W ψ (lz W i t)) (-(u + lυ W i u t))) (lα W i t)
def CenteredKernelCutoff (e₂ e₄ : ℝ) (ζ : ℝ → ℂ) (u : ℂ) : W.Pt i → ℂ :=
  coefficientwiseIntegralV W c i e₂ volume (KernelLineWeight W i vdm ψ η j e₄ ζ u) (fun t => Θφ W i u t + Θψ W i ψ u t) - fun _ => ζ 0 * ss W.S vdm h ψ η j
def PairingTail (e₃ : ℝ) (u u' : ℂ) (t t' : LineParameters h) : ℂ :=
  D (Θφ W i u t + Θψ W i ψ u t) (st (Θφ W i u' t' + Θψ W i ψ u' t')) -
  numReg (Θφ W i u t) (st (Θφ W i u' t')) (W.T i ^ e₃) * numReg (Θφ W i u t) (st (Θψ W i ψ u' t')) (W.T i ^ e₃) *
  numReg (Θψ W i ψ u t) (st (Θφ W i u' t')) (W.T i ^ e₃) * numReg (Θψ W i ψ u t) (st (Θψ W i ψ u' t')) (W.T i ^ e₃)
def LowProductTail (e₂ e₃ e₄ : ℝ) (u u' : ℂ) : W.Pt i → ℂ := coefficientwiseIntegralV W c i e₂ (volume : Measure (LineParameters h × LineParameters h))
  (fun t => KernelLineWeight W i vdm ψ η j e₄ (ηlo W i) u t.1 * conj (KernelLineWeight W i vdm ψ η j e₄ (ηlo W i) u' t.2) * PairingTail W i ψ e₃ u u' t.1 t.2)
  fun t => Θφ W i u t.1 + Θψ W i ψ u t.1 + st (Θφ W i u' t.2 + Θψ W i ψ u' t.2)
end Q
def MassWeightedMean (f : W.Pt i → ℝ) : ℝ := ∑ τ, W.mass i τ * f (W.ev i τ)

def Order (P : ∀ (B : Base) (_ : Consts) (_ : Set (Option B.Form)) (_ _ : ℕ) (_ _ _ : ℝ), TowerWithFamilies B → Prop) : Prop :=
  ∀ (B : Base) (c : Consts) (Y : Set (Option B.Form)) (p : ℂ[X]), 2 * A₁ B / ε₁ B + 1 ≤ c.A → IsFormClass₂ B c.R Y →
    Clears p Y (BoundedRankForms B c.R) → ∃ f₂ : ℝ, ∀ e₂ ≥ f₂, ∃ f₃ : ℝ, ∀ e₃ ≥ f₃, ∃ f₄ : ℝ, ∀ e₄ ≥ f₄, ∃ r N₀ : ℕ,
      ∀ W : TowerWithFamilies B, N₀ ≤ W.N → W.Ax c → P B c Y p.natDegree r e₂ e₃ e₄ W
def GoodMemberKernelEstimate : Prop := Order fun B c Y n₀ r e₂ _ e₄ W => ∀ M : ℕ, W.EventuallyWithUniformConstant fun i K => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ τ ∈ W.good i, ∀ u : ℂ, u.re = σ W → |u.im| ≤ 4 * W.T i →
    ‖ss W.S vdm _ ψ η j * CutoffExpSeriesValue W c i e₂ (aa B) u (W.ev i τ) + op (ηP W i (aa B)) (fun v =>
      (CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) v (W.ev i τ) + CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) v (W.ev i τ)) *
        CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) v (W.ev i τ)) u‖ ≤ K * W.X i ^ (-(M : ℝ))
def GoodMemberCutoffEstimate : Prop := Order fun B c _ _ _ e₂ _ _ W => ∀ M : ℕ, W.EventuallyWithUniformConstant fun i K => ∀ x : ℕ, x ≤ 3 * aa B + 4 →
  ∀ τ ∈ W.good i, ∀ u : ℂ, u.re = σ W → |u.im| ≤ 4 * W.T i →
    ‖CutoffExpSeriesValue W c i e₂ x u (W.ev i τ) - op (ηP W i x) (fun v => act W i (ηP W i (x + 1)) (V0i W c i e₂) v (W.ev i τ) *
      op (ηP W i (aa B - 1)) (fun v' => act W i (ηP W i (aa B)) (V0 W c i e₂) v' (W.ev i τ) *
        CutoffExpSeriesValue W c i e₂ (aa B) v' (W.ev i τ)) v) u‖ ≤ K * W.X i ^ (-(M : ℝ))
def CutoffMomentBound₂ : Prop := Order fun B c Y n₀ r e₂ _ e₄ W => W.EventuallyUpToEpsilonPower fun i K => ∀ m : ℕ, (m : ℝ) ≤ 1 / ε₁ B → ∀ u : ℂ, u.re = σ W →
  (∀ x : ℕ, x ≤ 3 * aa B + 5 → MassWeightedMean W i (fun z => ‖act W i (ηP W i x) (V0 W c i e₂) u z‖ ^ (2 * m)) ≤ K ∧
    MassWeightedMean W i (fun z => ‖act W i (ηP W i x) (V0i W c i e₂) u z‖ ^ (2 * m)) ≤ K) ∧
  ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
    MassWeightedMean W i (fun z => ‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) u z‖ ^ (2 * m)) ≤ K * W.T i ^ ((m : ℝ) / 10) ∧
    MassWeightedMean W i (fun z => ‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) u z‖ ^ (2 * m)) ≤ K * W.T i ^ (-20 * m * ε₁ B)
def GridMeanEstimate : Prop := Order fun _ c Y n₀ r e₂ e₃ e₄ W => W.EventuallyUpToEpsilonPower fun i K => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (θ : ℝ) (J : Finset ℤ) (g : ℤ → ℤ → W.Pt i → ℂ), (∀ t ∈ J, W.T i / 2 ≤ t + θ ∧ t + θ ≤ 3 * W.T i) →
    (∀ t t', g t t' ∈ W.Len i ((W.T i ^ e₃) ^ 4) ∧ W.nrm i 2 (g t t') ≤ 1) →
    ∑ t ∈ J, ∑ t' ∈ J, ‖W.E i fun z => g t t' z * CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (σ W + (t + θ : ℝ) * I) z *
      conj (CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (σ W + (t' + θ : ℝ) * I) z)‖ ≤ K * W.T i ^ (8 / 5 : ℝ)
def FlatDifferenceMeanBound : Prop := Order fun _ _ Y n₀ r _ e₃ _ W => W.EventuallyUpToEpsilonPower fun i K => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (θ : ℝ) (J : Finset ℤ) (s s' : LineParameters _), (∀ t ∈ J, W.T i / 2 ≤ t + θ ∧ t + θ ≤ 3 * W.T i) →
    ∑ t ∈ J, ∑ t' ∈ J, ‖PairingTail W i ψ e₃ (σ W + (t + θ : ℝ) * I) (σ W + (t' + θ : ℝ) * I) s s'‖ ≤ K * W.T i ^ (3 / 2 : ℝ)
def FlatReplacementEstimate : Prop := Order fun _ c Y n₀ r e₂ e₃ e₄ W => W.EventuallyUpToEpsilonPower fun i K => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (θ : ℝ) (J : Finset ℤ) (g : ℤ → ℤ → W.Pt i → ℂ), (∀ t ∈ J, W.T i / 2 ≤ t + θ ∧ t + θ ≤ 3 * W.T i) →
    (∀ t t', g t t' ∈ W.Len i ((W.T i ^ e₃) ^ 4) ∧ W.nrm i 2 (g t t') ≤ 1) →
    ∑ t ∈ J, ∑ t' ∈ J, ‖W.E i fun z => g t t' z *
      LowProductTail W c i vdm ψ η j e₂ e₃ e₄ (σ W + (t + θ : ℝ) * I) (σ W + (t' + θ : ℝ) * I) z‖ ≤ K * W.T i ^ (8 / 5 : ℝ)
def FlatTermBound : Prop := Order fun _ c Y n₀ r e₂ e₃ e₄ W => W.EventuallyWithUniformConstant fun i K => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (u u' : ℂ) (g : W.Pt i → ℂ), u.re = σ W → u'.re = σ W → |u.im| ≤ 3 * W.T i → |u'.im| ≤ 3 * W.T i →
    g ∈ W.Len i ((W.T i ^ e₃) ^ 4) → W.nrm i 2 g ≤ 1 →
    ‖W.E i fun z => g z * (CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) u z * conj (CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) u' z) -
      LowProductTail W c i vdm ψ η j e₂ e₃ e₄ u u' z)‖ ≤ K / W.T i
def Flat (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (e₂ e₃ e₄ : ℝ) (u u' : ℂ) (z : W.Pt i) : ℂ :=
  CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) u z * conj (CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) u' z) - LowProductTail W c i vdm ψ η j e₂ e₃ e₄ u u' z
def NonemptyConfigurationBound : Prop := Order fun _ c Y n₀ r e₂ e₃ e₄ W => W.EventuallyWithUniformConstant fun i K => ∃ σ', W.ι i ≤ σ' ∧ σ' ≤ c.y ∧
  ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j → ∀ (u u' : ℂ) (g : W.Pt i → ℂ), u.re = σ W → u'.re = σ W → |u.im| ≤ 3 * W.T i →
    |u'.im| ≤ 3 * W.T i → g ∈ W.Len i ((W.T i ^ e₃) ^ 4) → W.nrm i 2 g ≤ 1 →
    ‖W.nu c i σ' fun cf => if cf = [] then 0 else
      W.mean i (fun z => g z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z * W.Γs i 0 cf z.1) (W.J cf)‖ ≤ K / W.T i
def EmptyConfigurationBound : Prop := Order fun _ c Y n₀ r e₂ e₃ e₄ W => W.EventuallyWithUniformConstant fun i K =>
  ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j → ∀ (u u' : ℂ) (g : W.Pt i → ℂ), u.re = σ W → u'.re = σ W → |u.im| ≤ 3 * W.T i →
    |u'.im| ≤ 3 * W.T i → g ∈ W.Len i ((W.T i ^ e₃) ^ 4) → W.nrm i 2 g ≤ 1 →
    ‖W.E₀ i fun z => g z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z‖ ≤ K / W.T i
def DyadicIntegerInterval : Finset ℤ := Finset.Icc ⌈W.T i⌉ ⌊2 * W.T i⌋
def gp (t k : ℤ) : ℂ := σ W + ((t : ℝ) + k / (⌊W.𝓛 i ^ 2⌋₊ : ℝ) : ℝ) * I
def Nice (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (e₂ e₄ C'' : ℝ) (z : W.Pt i)
    (l : ℤ → ℝ) (P : ℤ → ℤ → ℂ) : Prop :=
  (∀ t, 0 ≤ l t ∧ l t ≤ 1) ∧ (∃ t ∈ DyadicIntegerInterval W i, l t = 1) ∧ (∑ t ∈ DyadicIntegerInterval W i, ∑ t' ∈ DyadicIntegerInterval W i, ‖P t t'‖ ^ 2 ≤ W.T i ^ (6 * ε₁ B)) ∧
  ∀ k : ℤ, |(k : ℝ)| ≤ ⌊W.𝓛 i ^ 2⌋₊ * W.T i ^ ε₁ B →
    (∀ t ∈ DyadicIntegerInterval W i, (∀ x : ℕ, x ≤ 3 * aa B + 5 → ‖act W i (ηP W i x) (V0 W c i e₂) (gp W i t k) z‖ ≤ W.T i ^ ε₁ B ∧
        ‖act W i (ηP W i x) (V0i W c i e₂) (gp W i t k) z‖ ≤ W.T i ^ ε₁ B) ∧
      ‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) (gp W i t k) z‖ ≤ W.T i ^ (-9 * ε₁ B) ∧
      ‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (gp W i t k) z‖ ≤ W.T i) ∧
    (∑ t ∈ DyadicIntegerInterval W i, ∑ t' ∈ DyadicIntegerInterval W i, ‖∑ s ∈ DyadicIntegerInterval W i, P t s * CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (gp W i s k) z * P s t'‖ ^ 2 ≤
      W.T i ^ (-1 / 5 : ℝ)) ∧
    Real.sqrt (∑ t ∈ DyadicIntegerInterval W i, ‖∑ t' ∈ DyadicIntegerInterval W i, P t t' * l t' * CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) (gp W i t' k) z -
        l t * CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) (gp W i t k) z‖ ^ 2) ≤
      W.T i ^ (1 - C'') * (⨆ z', Real.sqrt (∑ t ∈ DyadicIntegerInterval W i, ‖l t * CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) (gp W i t k) z'‖ ^ 2)) +
        W.T i ^ 2 / W.X i
def Pick : Prop := ∀ (B : Base) (c : Consts) (Y : Set (Option B.Form)) (p : ℂ[X]), 2 * A₁ B / ε₁ B + 1 ≤ c.A → IsFormClass₂ B c.R Y →
  Clears p Y (BoundedRankForms B c.R) → ∃ f₂ : ℝ, ∀ e₂ ≥ f₂, ∀ C'' : ℝ, ∃ f₄ : ℝ, ∀ e₄ ≥ f₄, ∃ r N₀ : ℕ, ∀ W : TowerWithFamilies B, N₀ ≤ W.N → W.Ax c →
    W.EventuallyWithUniformConstant fun i _ => W.T i ^ (-ε₁ B / 2) ≤ W.TotalGoodMass i → ∀ vdm ψ η j, Adm W i Y p.natDegree r vdm ψ η j →
      ∃ τ ∈ W.good i, ∃ l P, Nice W c i vdm ψ η j e₂ e₄ C'' (W.ev i τ) l P
def Short : Prop := ∀ (B : Base) (c : Consts) (e₂ : ℝ), 0 ≤ e₂ → ∃ C' : ℝ, ∀ W : TowerWithFamilies B, W.Ax c → W.EventuallyWithUniformConstant fun i K =>
  ∀ x : ℕ, x ≤ A₁ B → ∀ u : ℂ, u.re = σ W → CutoffExpSeriesValue W c i e₂ x u ∈ W.Len i (K * W.T i ^ C') ∧ ∀ z z' : W.Pt i,
    ‖act W i (ηP W i x) (powerSeriesExp (lin fun p _ => β W c i e₂ p z - β W c i e₂ p z')) u z‖ ≤ K * W.T i ^ C'

def ExpSum (σ a b : ℝ) (F : ℂ → ℂ) : Prop := ∃ (s : Finset ℝ) (f : ℝ → ℂ), (∀ ν ∈ s, |ν| ≤ a) ∧ ∑ ν ∈ s, ‖f ν‖ ≤ b ∧
  ∀ u : ℂ, u.re = σ → F u = ∑ ν ∈ s, f ν * exp (-(ν * u))
def TrivialSumBound : Prop := Order fun B c Y n₀ r e₂ _ e₄ W => ∃ C' : ℝ, W.EventuallyWithUniformConstant fun i K => ∀ z : W.Pt i,
  (∀ x : ℕ, x ≤ 3 * aa B + 5 → ∀ Φ ∈ [V0 W c i e₂, V0i W c i e₂, BiasedQuadraticExpSeries W c i e₂],
    ExpSum (σ W) (A₁ B * lX W i) (K * W.X i ^ C') fun u => act W i (ηP W i x) Φ u z) ∧
  ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j → ∀ ζ ∈ [ηlo W i, ηhi W i],
    ExpSum (σ W) (A₁ B * lX W i) (K * W.X i ^ C') fun u => CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u z

def Grid : Prop := ∀ (n : ℕ) (η : ℝ → ℂ), 1 ≤ n → ContDiff ℝ ∞ η → tsupport η ⊆ Set.Ioo (-Real.pi * n) (Real.pi * n) →
  ∀ ν : ℝ, |ν| < Real.pi * n →
    HasSum (fun k : ℤ => hat η (k / n * I) / (2 * Real.pi * n) * exp (-(ν * (k / n * I)))) (η ν)
def Gallagher : Prop := ∃ K : ℝ, ∀ (a : ℕ+ → ℂ) (T t₀ : ℝ), 1 ≤ T → Summable (fun m => ‖a m‖) →
  ∫ t in t₀..(t₀ + T), ‖∑' m : ℕ+, a m * ((m : ℕ) : ℂ) ^ (-(t * I))‖ ^ 2 ≤
    K * T ^ 2 * ∫ y : ℝ, (∑' m : ℕ+, if y < Real.log (m : ℕ) ∧ Real.log (m : ℕ) ≤ y + 1 / T then ‖a m‖ else 0) ^ 2
def Spaced : Prop := ∀ (f : ℝ → ℂ) (θ : ℝ) (a b : ℤ), a ≤ b → ContDiff ℝ 1 f →
  ∑ t ∈ Finset.Icc a b, ‖f (t + θ)‖ ^ 2 ≤ ∫ t in (a + θ - 1 / 2)..(b + θ + 1 / 2), (2 * ‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2)
def ShortSum : Prop := ∀ (ϑ C : ℝ) (r : ℕ), 0 < ϑ → ϑ ≤ 1 → 0 ≤ C → ∃ K : ℝ, ∀ (d : ℕ+ → ℝ) (G : ℂ → ℂ) (κ Q T x : ℝ),
  (∀ m, 0 ≤ d m) → 1 ≤ T → Real.exp (2 / ϑ) ≤ x → AnalyticOnNhd ℂ G {z | -ϑ ≤ z.re} →
  (∀ z : ℂ, 0 < z.re → HasSum (fun m : ℕ+ => (d m : ℂ) * ((m : ℕ) : ℂ) ^ (-z)) (G z / z ^ r)) →
  (∀ z : ℂ, -ϑ ≤ z.re → ‖G z‖ ≤ Q * (1 + ‖z‖) ^ C) → (∀ z : ℂ, ‖z‖ ≤ 1 / Real.log x → ‖G z‖ ≤ κ) →
  ∑' m : ℕ+, (if x < (m : ℕ) ∧ ((m : ℕ) : ℝ) ≤ x + x / T then d m else 0) ≤
    K * (κ * Real.log x ^ r / T + Q * T ^ (C + 1) * x ^ (-ϑ))
def Vdm : Prop := ∀ (h : ℕ) (p : ℂ[X]) (x : Fin h → ℂ), p.Monic → (Matrix.vandermonde x).det =
  (Matrix.of fun a b : Fin h => if (b : ℕ) < p.natDegree then x a ^ (b : ℕ) else x a ^ (b - p.natDegree) * p.eval (x a)).det
end ArtinGalois.A9
