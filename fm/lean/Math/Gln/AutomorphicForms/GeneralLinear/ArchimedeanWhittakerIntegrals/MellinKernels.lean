import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittaker.Basic

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

def InvGammaStripBound : Prop := ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖(Gamma s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|)
def St_rc : Prop := ∀ (𝕜 : Type) [RCLike 𝕜], (∀ x y : 𝕜, cc (x + y) = cc x + cc y ∧ cc (x * y) = cc x * cc y ∧ ‖cc x‖ = ‖x‖) ∧ cc (1 : 𝕜) = 1 ∧
  Continuous (cc : 𝕜 → ℂ) ∧ ((dd 𝕜 = 1 ∧ ∀ x : 𝕜, RCLike.im x = 0) ∨ (dd 𝕜 = 2 ∧ Function.Bijective (cc : 𝕜 → ℂ)))
def ModulusCharacterKernelRules : Prop := ∀ (𝕜 : Type) [RCLike 𝕜], (∀ x y : 𝕜, md (x * y) = md x * md y) ∧ (∀ x : 𝕜, x ≠ 0 → 0 < md x) ∧ Continuous (md : 𝕜 → ℝ) ∧
  (∀ x : CharacterEntry, Continuous (ch x : 𝕜ˣ → ℂ) ∧ ch x (1 : 𝕜ˣ) = 1 ∧ ∀ t u : 𝕜ˣ, ch x (t * u) = ch x t * ch x u ∧ ch x t ≠ 0 ∧ ch x t⁻¹ = (ch x t)⁻¹ ∧
    ch (-x) t = (ch x t)⁻¹ ∧ ‖ch x t‖ = md t.val ^ x.2.re ∧ ch x t = ch (x.1, 0) t * exp (x.2 * Real.log (md t.val))) ∧
  (∀ (x y : CharacterEntry) (t : 𝕜ˣ), ch (x + y) t = ch x t * ch y t) ∧ (∀ (i : ℤ) (t : 𝕜ˣ), wt 𝕜 i = 0 → ch (i, 0) t = 1) ∧
  (∀ i : ℤ, wt 𝕜 i ≠ 0 → ∃ u : 𝕜ˣ, ‖u.val‖ = 1 ∧ ch (i, 0) u ≠ 1) ∧
  ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → (∀ x, IsRapidDecayAtZeroAndInfinity fun t => k t * ch x t) ∧ (∀ x, IsRapidDecayAtZeroAndInfinity fun t => k t / ch x t) ∧ (∀ a : 𝕜ˣ, IsRapidDecayAtZeroAndInfinity fun t => k (a * t)) ∧ (∀ a : 𝕜ˣ, IsRapidDecayAtZeroAndInfinity fun t => k (a / t)) ∧
    ∀ k', IsRapidDecayAtZeroAndInfinity k' → IsRapidDecayAtZeroAndInfinity fun t => k t + k' t
def GammaFactorsEntireGaussianDecay : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry), Differentiable ℂ (GaussianGammaProductLeft 𝕜 L) ∧ Differentiable ℂ (GaussianGammaProductRight 𝕜 L) ∧ (L ≠ 0 → ∀ a b : ℝ, ∃ C, ∀ s : ℂ,
  a ≤ s.re → s.re ≤ b → ‖GaussianGammaProductLeft 𝕜 L s‖ ≤ C * Real.exp (-s.im ^ 2 / 2) ∧ ‖GaussianGammaProductRight 𝕜 L s‖ ≤ C * Real.exp (-s.im ^ 2 / 2))
def St_sh : Prop := ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * Real.exp (-s.im ^ 2 / 2)) →
  ∀ σ σ' : ℝ, ∫ y : ℝ, F (σ + y * I) = ∫ y : ℝ, F (σ' + y * I)
def St_sc : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ a : 𝕜, a ≠ 0 →
  μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ
def UnitsIntegralIsHaar : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → BorelSpace 𝕜ˣ ∧
  ∃ ν : Measure 𝕜ˣ, ν.IsHaarMeasure ∧ ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν
def St_pol : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∃ c : ℝ, 0 < c ∧
  ∀ (i : ℤ) (F : ℝ → ℂ), UnitsIntegral μ (fun t => ch (i, 0) t * F (md t.val)) = (if wt 𝕜 i = 0 then c * ∫ r in Ioi (0 : ℝ), F r / r else 0) ∧
    (ContinuousOn F (Ioi 0) → IntegrableOn (fun r => F r / r) (Ioi 0) → IUc μ fun t => ch (i, 0) t * F (md t.val))
def FactorKernelDecayContourShift : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (i : ℤ), IsRapidDecayAtZeroAndInfinity (leftFactorKernel i : 𝕜ˣ → ℂ) ∧ IsRapidDecayAtZeroAndInfinity (rightFactorKernel i : 𝕜ˣ → ℂ) ∧ ∀ (σ : ℝ) (t : 𝕜ˣ),
  leftFactorKernel i t = ch (i, 0) t * ∫ y : ℝ, GaussianGammaProductLeft 𝕜 {(i, 0)} (σ + y * I) * exp ((σ + y * I) * Real.log (md t.val)) ∧
  rightFactorKernel i t = ch (i, 0) t * ∫ y : ℝ, GaussianGammaProductRight 𝕜 {(i, 0)} (σ + y * I) * exp ((σ + y * I) * Real.log (md t.val))
def KernelMellinTransforms : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∃ c : ℂ, c ≠ 0 ∧ ∀ (i j : ℤ) (s : ℂ),
  UnitsMellinTransform μ (leftFactorKernel i) (j, s) = (if wt 𝕜 (i - j) = 0 then c * GaussianGammaProductLeft 𝕜 {(i, 0)} s else 0) ∧ UnitsMellinTransform μ (rightFactorKernel i) (j, s) = if wt 𝕜 (i - j) = 0 then c * GaussianGammaProductRight 𝕜 {(i, 0)} s else 0
def UnitsConvolutionRules : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' →
  IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k') ∧ cvU μ k k' = cvU μ k' k ∧ (∀ x, UnitsMellinTransform μ (cvU μ k k') x = UnitsMellinTransform μ k x * UnitsMellinTransform μ k' x) ∧
  (∀ x t, cvU μ k k' t / ch x t = cvU μ (fun u => k u / ch x u) (fun u => k' u / ch x u) t) ∧
  ∀ k'', IsRapidDecayAtZeroAndInfinity k'' → cvU μ (cvU μ k k') k'' = cvU μ k (cvU μ k' k'')
def St_kl : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∃ c : ℂ, c ≠ 0 ∧
  ∀ (i : ℤ) (k₀ : 𝕜ˣ → ℂ), IsRapidDecayAtZeroAndInfinity k₀ → ∀ L : List CharacterEntry, IsRapidDecayAtZeroAndInfinity (leftListKernel μ i k₀ L) ∧ IsRapidDecayAtZeroAndInfinity (rightListKernel μ i k₀ L) ∧
    (∀ s, UnitsMellinTransform μ (leftListKernel μ i k₀ L) (i, s) = c ^ L.length * GaussianGammaProductLeft 𝕜 ((L : Multiset CharacterEntry).map (· + (i, 0))) s * UnitsMellinTransform μ k₀ (i, s) ∧
      UnitsMellinTransform μ (rightListKernel μ i k₀ L) (i, s) = c ^ L.length * GaussianGammaProductRight 𝕜 ((L : Multiset CharacterEntry).map (· + (i, 0))) s * UnitsMellinTransform μ k₀ (i, s)) ∧
    (∀ L', L.Perm L' → leftListKernel μ i k₀ L = leftListKernel μ i k₀ L' ∧ rightListKernel μ i k₀ L = rightListKernel μ i k₀ L') ∧
    (∀ L', leftListKernel μ i k₀ (L ++ L') = leftListKernel μ i (leftListKernel μ i k₀ L') L ∧ rightListKernel μ i k₀ (L ++ L') = rightListKernel μ i (rightListKernel μ i k₀ L') L) ∧
    ∀ k, IsRapidDecayAtZeroAndInfinity k → leftListKernel μ i (cvU μ k k₀) L = cvU μ k (leftListKernel μ i k₀ L) ∧ rightListKernel μ i (cvU μ k k₀) L = cvU μ k (rightListKernel μ i k₀ L)

end GeneralLinearForms.ArchimedeanWhittakerIntegrals
