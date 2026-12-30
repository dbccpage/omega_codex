import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.StripSplitting.RemovablePole

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
open MeasureTheory
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem ofReal_add_mul_I_mem_strip (s t x y : ℝ) (h1 : s < x) (h2 : x < t) : (x : ℂ) + y * Complex.I ∈ OpenVerticalStrip s t := by
  constructor <;> simpa

theorem continuous_on_verticalLine_of_differentiableOn (s t x : ℝ) (h1 : s < x) (h2 : x < t) (f : ℂ → E) (hf : DifferentiableOn ℂ f (OpenVerticalStrip s t)) :
    Continuous fun y : ℝ => f (x + y * Complex.I) :=
  hf.continuousOn.comp_continuous (by fun_prop) fun y : ℝ => ofReal_add_mul_I_mem_strip s t x y h1 h2

theorem integral_poleRemovedIntegrand_verticalLine (M s t B x : ℝ) (hM : 0 < M) (f : ℂ → E) (hf : DifferentiableOn ℂ f (OpenVerticalStrip s t))
    (hb : ∀ u ∈ OpenVerticalStrip s t, ‖f u‖ ≤ B) (x1 : s < x) (x2 : x < t) (z : ℂ) (h1 : x - z.re ≠ 0) (h2 : 0 < x - z.re + M) :
    ∫ y : ℝ, gg M f z (x + y * Complex.I) = TT M x f z - VerticalKernelIntegral M (x - z.re) • f z := by
  have e : (fun y : ℝ => gg M f z (x + y * Complex.I)) = fun y : ℝ =>
      kk M (x + y * Complex.I - z) • f (x + y * Complex.I) - kk M (x + y * Complex.I - z) • f z := by
    funext y
    rw [poleRemovedIntegrand_of_ne M f z _ fun h => h1 (by simp [← h]), smul_sub]
  rw [e, integral_sub
    (integrable_kk_smul_vertical M x B hM _ (continuous_on_verticalLine_of_differentiableOn s t x x1 x2 f hf) (fun y : ℝ => hb _ (ofReal_add_mul_I_mem_strip s t x y x1 x2)) z h1 h2)
    (integrable_kk_smul_vertical M x ‖f z‖ hM (fun _ : ℝ => f z) continuous_const (fun _ : ℝ => le_rfl) z h1 h2),
    integral_smul_const, integral_cauchyKernel_verticalLine, TT]

theorem lineTransform_jump (hS : Shift_Cut) (M s t B a b : ℝ) (hM : t - s < M) (f : ℂ → E)
    (hf : DifferentiableOn ℂ f (OpenVerticalStrip s t)) (hb : ∀ u ∈ OpenVerticalStrip s t, ‖f u‖ ≤ B) (a1 : s < a) (b2 : b < t) (z : ℂ)
    (hz : z ∈ OpenVerticalStrip a b) :
    (VerticalKernelIntegral M 1 - VerticalKernelIntegral M (-(M / 2)))⁻¹ • TT M b f z = f z + (VerticalKernelIntegral M 1 - VerticalKernelIntegral M (-(M / 2)))⁻¹ • TT M a f z := by
  obtain ⟨z1, z2⟩ := hz
  have hM0 : 0 < M := by linarith
  have hz' : z ∈ OpenVerticalStrip s t := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := norm_poleRemovedIntegrand_le M s t B hM f hf hb z hz'
  have h := hS E s a b t C (gg M f z) a1 (by linarith) b2 (differentiableOn_poleRemovedIntegrand M s t hM f hf z hz')
    fun u u1 u2 => hC u ⟨by linarith, by linarith⟩
  rw [integral_poleRemovedIntegrand_verticalLine M s t B a hM0 f hf hb a1 (by linarith) z (by linarith) (by linarith),
    integral_poleRemovedIntegrand_verticalLine M s t B b hM0 f hf hb (by linarith) b2 z (by linarith) (by linarith),
    verticalKernelIntegral_eq_of_mem hS M (-M) 0 (a - z.re) (-(M / 2)) hM0 (by linarith) (by linarith) (by linarith) (by linarith)
      le_rfl (Or.inr le_rfl),
    verticalKernelIntegral_eq_of_mem hS M 0 (b - z.re + 2) (b - z.re) 1 hM0 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (Or.inl le_rfl)] at h
  have h' : TT M b f z = (VerticalKernelIntegral M 1 - VerticalKernelIntegral M (-(M / 2))) • f z + TT M a f z := by
    rw [sub_smul, ← sub_add_cancel (TT M b f z) (VerticalKernelIntegral M 1 • f z), ← h]
    abel
  rw [h', smul_add, smul_smul, inv_mul_cancel₀ (verticalKernelIntegral_sub_ne_zero M hM0), one_smul]

theorem differentiableOn_of_eqOn_open_cover (U V W : Set ℂ) (hV : IsOpen V) (hW : IsOpen W) (hU : ∀ z ∈ U, z ∈ V ∨ z ∈ W) (l g h : ℂ → E)
    (hg : DifferentiableOn ℂ g V) (hh : DifferentiableOn ℂ h W) (e1 : ∀ z ∈ V, l z = g z)
    (e2 : ∀ z ∈ W, l z = h z) : DifferentiableOn ℂ l U := by
  intro z hz
  rcases hU z hz with k | k
  · exact ((hg.congr e1).differentiableAt (hV.mem_nhds k)).differentiableWithinAt
  · exact ((hh.congr e2).differentiableAt (hW.mem_nhds k)).differentiableWithinAt

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
