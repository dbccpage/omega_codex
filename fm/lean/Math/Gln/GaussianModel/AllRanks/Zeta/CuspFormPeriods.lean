import Gln.GaussianModel.AllRanks.Zeta.Growth
import Gln.GaussianModel.AllRanks.Zeta.LaplaceTransform

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Grand.Zeta

open MeasureTheory Filter Topology Function
open RamanujanBound.Cusp (GA)
open Grand.Cusp (detNorm)
open scoped ENNReal

structure Form (n : ℕ) (E : Type) [Field E] [NumberField E] where
  μ : Measure (GA n E)
  phase : GA n E → ℂ
  measurable : Measurable phase
  norm_le (γ) : ‖phase γ‖ ≤ 1
  frame : ∀ᵐ γ ∂μ, IsFrame γ
  moments (K : ℕ) : Integrable (fun γ => size γ ^ K) μ

namespace Form

variable {E : Type} [Field E] [NumberField E] {n : ℕ} {ι X B B' : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup B'] [NormedSpace ℂ B'] [Countable ι]
  [MeasurableSpace X] {ν : Measure X} [SFinite ν] (f : Form n E) {𝓕 𝓖 : GA n E → B} {a : GA n E → ℝ≥0∞} {σ : ℝ}

instance : IsFiniteMeasure f.μ := by simpa [integrable_const_iff] using f.moments 0

def period (𝓕 : GA n E → B) (u : ℝ) : B := ∫ γ, f.phase γ • 𝓕 (ray u * γ) ∂f.μ

def HasPeriod (𝓕 : GA n E → B) : Prop := ∀ u, Integrable (fun γ => f.phase γ • 𝓕 (ray u * γ)) f.μ

structure Entire (𝓕 : GA n E → B) : Prop where
  slice : f.HasPeriod 𝓕
  fast : Fast (f.period 𝓕)

@[simp] theorem period_zero : f.period (fun _ => (0 : B)) = fun _ => 0 := by ext; simp [period]

theorem period_smul (c : ℂ) (𝓕 : GA n E → B) : f.period (fun γ => c • 𝓕 γ) = fun u => c • f.period 𝓕 u := by
  ext; simp only [period, smul_comm _ c, integral_smul]

theorem period_neg (𝓕 : GA n E → B) : f.period (fun γ => -𝓕 γ) = fun u => -f.period 𝓕 u := by simpa using f.period_smul (-1) 𝓕

theorem period_ray (a : ℝ) (𝓕 : GA n E → B) : f.period (fun γ => 𝓕 (ray a * γ)) = fun u => f.period 𝓕 (a + u) := by
  ext; simp only [period, ray_add, mul_assoc]

theorem period_congr [NeZero n] {u : ℝ} (h : ∀ γ, detNorm γ = Real.exp u → 𝓕 γ = 𝓖 γ) : f.period 𝓕 u = f.period 𝓖 u :=
  integral_congr_ae (f.frame.mono fun γ m => congrArg _ (h _ (by simp [m.det])))

theorem period_log [NeZero n] (𝓕 : GA n E → B) : f.period (fun γ => Real.log (detNorm γ) • 𝓕 γ) = fun u => u • f.period 𝓕 u :=
  funext fun u => (f.period_congr fun γ e => by simp [e]).trans (congrFun (f.period_smul u 𝓕) u)

theorem enorm_phase_smul (γ) (b : B) : ‖f.phase γ • b‖ₑ ≤ ‖b‖ₑ := by rw [enorm_le_iff_norm_le, norm_smul]; grw [f.norm_le, one_mul]

theorem enorm_period_le (𝓕 : GA n E → B) (u) : ‖f.period 𝓕 u‖ₑ ≤ ∫⁻ γ, ‖𝓕 (ray u * γ)‖ₑ ∂f.μ :=
  (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun _ => f.enorm_phase_smul ..)

theorem measurable_period (m : StronglyMeasurable 𝓕) : StronglyMeasurable (f.period 𝓕) :=
  ((f.measurable.comp measurable_snd).stronglyMeasurable.smul (m.comp_measurable (continuous_ray.fst'.mul continuous_snd).measurable)).integral_prod_right'

theorem lintegral_le {K : ℕ} {C : ℝ} (h : ∀ γ, IsFrame γ → a γ ≤ .ofReal (C * size γ ^ K)) : ∫⁻ γ, a γ ∂f.μ ≤ .ofReal (C * ∫ γ, size γ ^ K ∂f.μ) := by
  have p (γ : GA n E) := (pow_pos (size_pos γ) K).le
  rw [ENNReal.ofReal_mul' (integral_nonneg p), ofReal_integral_eq_lintegral_ofReal (f.moments K) (.of_forall p), ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono_ae (f.frame.mono fun γ m => (h γ m).trans (ENNReal.ofReal_mul' (p γ)).le)

theorem lintegral_slow (h : Slow a) (u) : ∫⁻ γ, a (ray u * γ) ∂f.μ < ⊤ := have ⟨_, _, h⟩ := h u; (f.lintegral_le h).trans_lt ENNReal.ofReal_lt_top

theorem lintegral_moderate (h : Moderate σ a) : ∃ C ≥ 0, ∀ u, ∫⁻ γ, a (ray u * γ) ∂f.μ ≤ .ofReal (C * Real.exp (σ * u)) :=
  have ⟨K, C, p, h⟩ := h
  ⟨C * ∫ γ, size γ ^ K ∂f.μ, mul_nonneg p (integral_nonneg fun γ => (pow_pos (size_pos γ) K).le), fun u => by rw [mul_right_comm]; exact f.lintegral_le (h u)⟩

theorem hasPeriod_of_slow (m : StronglyMeasurable 𝓕) (h : Slow (‖𝓕 ·‖ₑ)) : f.HasPeriod 𝓕 := fun u =>
  ⟨(f.measurable.stronglyMeasurable.smul (m.comp_measurable (continuous_const_mul _).measurable)).aestronglyMeasurable,
    (lintegral_mono fun _ => f.enorm_phase_smul ..).trans_lt (f.lintegral_slow h u)⟩

theorem entire_of_bounds (m : StronglyMeasurable 𝓕) (h : IsSparse (‖𝓕 ·‖ₑ)) (k : IsDense (‖𝓕 ·‖ₑ)) : f.Entire 𝓕 := by
  refine ⟨f.hasPeriod_of_slow m h.slow, fast_of_le (f.measurable_period m).aestronglyMeasurable fun σ => ?_⟩
  obtain ⟨C, p, l⟩ := f.lintegral_moderate (h.moderate k σ)
  exact ⟨C, fun u => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (by rw [ofReal_norm]; exact (f.enorm_period_le _ u).trans (l u))⟩

theorem tsum_period_le {𝓕 : ι → GA n E → B} (m : ∀ i, StronglyMeasurable (𝓕 i)) (u) :
    ∑' i, ∫⁻ γ, ‖f.phase γ • 𝓕 i (ray u * γ)‖ₑ ∂f.μ ≤ ∫⁻ γ, ∑' i, ‖𝓕 i (ray u * γ)‖ₑ ∂f.μ := by
  rw [lintegral_tsum fun i => by exact ((m i).comp_measurable (continuous_const_mul (ray u)).measurable).enorm.aemeasurable]
  gcongr; exact f.enorm_phase_smul ..

theorem period_tsum {𝓕 : ι → GA n E → B} (m : ∀ i, StronglyMeasurable (𝓕 i)) (h : Slow fun γ => ∑' i, ‖𝓕 i γ‖ₑ) :
    f.period (fun γ => ∑' i, 𝓕 i γ) = fun u => ∑' i, f.period (𝓕 i) u := by
  ext u
  simp only [period, ← tsum_const_smul'']
  exact integral_tsum (fun i => (f.hasPeriod_of_slow (m i) (h.mono fun γ => ENNReal.le_tsum (f := (‖𝓕 · γ‖ₑ)) i) u).1) ((f.tsum_period_le m u).trans_lt (f.lintegral_slow h u)).ne

theorem hasSum_moment [CompleteSpace B] {𝓕 : ι → GA n E → B} (m : ∀ i, StronglyMeasurable (𝓕 i)) (h : IsSparse fun γ => ∑' i, ‖𝓕 i γ‖ₑ)
    (k : IsDense fun γ => ∑' i, ‖𝓕 i γ‖ₑ) (j s) : HasSum (fun i => moment (f.period (𝓕 i)) j s) (moment (f.period fun γ => ∑' i, 𝓕 i γ) j s) := by
  have l (u) := (ENNReal.tsum_le_tsum fun i => enorm_integral_le_lintegral_enorm _).trans (f.tsum_period_le m u)
  have fin (u) : Summable fun i => ‖f.period (𝓕 i) u‖ := tsum_enorm_ne_top_iff_summable_norm.1 ((l u).trans_lt (f.lintegral_slow h.slow u)).ne
  have : Fast fun u => ((∑' i, ‖f.period (𝓕 i) u‖ₑ).toReal : ℂ) := fast_of_le
    (Complex.measurable_ofReal.comp (Measurable.tsum fun i => (f.measurable_period (m i)).enorm).ennreal_toReal).aestronglyMeasurable fun σ =>
      have ⟨C, p, b⟩ := f.lintegral_moderate (h.moderate k σ)
      ⟨C, fun u => by simpa using! ENNReal.toReal_le_of_le_ofReal (by positivity) ((l u).trans (b u))⟩
  rw [f.period_tsum m h.slow]
  refine hasSum_integral_of_dominated_convergence (fun i u => ‖((u : ℂ) ^ j * Complex.exp (s * u))‖ * ‖f.period (𝓕 i) u‖)
    (fun i => .smul (by fun_prop) (f.measurable_period (m i)).aestronglyMeasurable) (fun i => .of_forall fun u => (norm_smul ..).le)
    (.of_forall fun u => (fin u).mul_left _) ((this.integrable j s).norm.congr (.of_forall fun u => ?_)) (.of_forall fun u => (fin u).of_norm.hasSum.const_smul _)
  dsimp only
  rw [tsum_mul_left, norm_smul, Complex.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.tsum_toReal_eq (by simp)]; rfl

theorem integrable_prod {𝓕 : X → GA n E → B} (m : StronglyMeasurable (uncurry 𝓕)) (h : Slow fun γ => ∫⁻ x, ‖𝓕 x γ‖ₑ ∂ν) (u) :
    Integrable (uncurry fun γ x => f.phase γ • 𝓕 x (ray u * γ)) (f.μ.prod ν) :=
  ⟨((f.measurable.comp measurable_fst).stronglyMeasurable.smul (m.comp_measurable (measurable_snd.prodMk
      ((continuous_const_mul (ray u)).measurable.comp measurable_fst)))).aestronglyMeasurable,
    (lintegral_prod_le _).trans_lt ((lintegral_mono fun _ => lintegral_mono fun _ => f.enorm_phase_smul ..).trans_lt (f.lintegral_slow h u))⟩

theorem period_integral {𝓕 : X → GA n E → B} (m : StronglyMeasurable (uncurry 𝓕)) (h : Slow fun γ => ∫⁻ x, ‖𝓕 x γ‖ₑ ∂ν) :
    f.period (fun γ => ∫ x, 𝓕 x γ ∂ν) = fun u => ∫ x, f.period (𝓕 x) u ∂ν := by
  ext u; simp only [period, ← integral_smul]; exact integral_integral_swap (f.integrable_prod m h u)

variable {f}

namespace HasPeriod

theorem add (h : f.HasPeriod 𝓕) (k : f.HasPeriod 𝓖) : f.HasPeriod fun γ => 𝓕 γ + 𝓖 γ := fun u => by simpa only [smul_add] using! (h u).add (k u)
theorem smul (h : f.HasPeriod 𝓕) (c : ℂ) : f.HasPeriod fun γ => c • 𝓕 γ := fun u => by simpa only [smul_comm _ c] using! (h u).smul c
theorem neg (h : f.HasPeriod 𝓕) : f.HasPeriod fun γ => -𝓕 γ := by simpa using h.smul (-1)
theorem map (h : f.HasPeriod 𝓕) (L : B →L[ℂ] B') : f.HasPeriod fun γ => L (𝓕 γ) := fun u => by simpa using L.integrable_comp (h u)

theorem period_add (h : f.HasPeriod 𝓕) (k : f.HasPeriod 𝓖) : f.period (fun γ => 𝓕 γ + 𝓖 γ) = fun u => f.period 𝓕 u + f.period 𝓖 u := by
  ext u; simp only [period, smul_add, integral_add (h u) (k u)]

theorem period_sub (h : f.HasPeriod 𝓕) (k : f.HasPeriod 𝓖) : f.period (fun γ => 𝓕 γ - 𝓖 γ) = fun u => f.period 𝓕 u - f.period 𝓖 u := by
  simp only [sub_eq_add_neg, h.period_add k.neg, period_neg]

theorem period_map [CompleteSpace B] [CompleteSpace B'] (h : f.HasPeriod 𝓕) (L : B →L[ℂ] B') : f.period (fun γ => L (𝓕 γ)) = fun u => L (f.period 𝓕 u) := by
  ext u; simp only [period, ← L.integral_comp_comm (h u), map_smul]

end HasPeriod

namespace Entire

theorem add (h : f.Entire 𝓕) (k : f.Entire 𝓖) : f.Entire fun γ => 𝓕 γ + 𝓖 γ := ⟨h.1.add k.1, h.1.period_add k.1 ▸ h.2.add k.2⟩
theorem smul (h : f.Entire 𝓕) (c : ℂ) : f.Entire fun γ => c • 𝓕 γ := ⟨h.1.smul c, f.period_smul c 𝓕 ▸ h.2.smul c⟩
theorem neg (h : f.Entire 𝓕) : f.Entire fun γ => -𝓕 γ := by simpa using h.smul (-1)
theorem sub (h : f.Entire 𝓕) (k : f.Entire 𝓖) : f.Entire fun γ => 𝓕 γ - 𝓖 γ := by simpa only [sub_eq_add_neg] using h.add k.neg
theorem map [CompleteSpace B] [CompleteSpace B'] (h : f.Entire 𝓕) (L : B →L[ℂ] B') : f.Entire fun γ => L (𝓕 γ) := ⟨h.1.map L, h.1.period_map L ▸ h.2.map L⟩

theorem dilate (h : f.Entire 𝓕) (a : ℝ) : f.Entire fun γ => 𝓕 (ray a * γ) :=
  ⟨fun u => by simpa only [ray_add, mul_assoc] using h.1 (a + u), f.period_ray a 𝓕 ▸ h.2.shift a⟩

theorem log [NeZero n] (h : f.Entire 𝓕) : f.Entire fun γ => Real.log (detNorm γ) • 𝓕 γ :=
  ⟨fun u => (h.1.smul u u).congr (f.frame.mono fun γ m => by simp [m.det]), f.period_log 𝓕 ▸ h.2.mul⟩

end Grand.Zeta.Form.Entire
