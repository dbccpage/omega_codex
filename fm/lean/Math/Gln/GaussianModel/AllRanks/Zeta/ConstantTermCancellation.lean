import Gln.GaussianModel.AllRanks.Zeta.ConstantTerms
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.NearIdentity

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Topology Grand.Cusp
open Filter hiding join
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Edge (join block parabolic face)
open RamanujanBound.Cusp.Volume (corner)
open Module (finrank)

variable {n : ℕ} {E : Type} [Field E] [NumberField E] {ι : Type} {F F' Z Z' : ι → Mat n (n + 1) E → ℂ} {f : GA n E → ℂ} {C : Set (GA (n + 1) E)} {σ τ : ℝ} {l l' : Filter ℝ}

def Grade (σ : ℝ) (a : GA n E → ℝ≥0∞) : Prop := ∃ K : ℕ, ∃ C ≥ 0, ∀ g, a g ≤ .ofReal (C * exp (-σ * detPos g) * height g ^ K)

def total (F : ι → Mat n (n + 1) E → ℂ) (g : GA (n + 1) E) : ℂ := ∑' U, thetaSum (F U) g

structure IsHalf (l : Filter ℝ) (F : ι → Mat n (n + 1) E → ℂ) : Prop where
  bruhat (U) : IsBruhat (F U)
  continuous : Continuous (total F)
  unramified : ∀ᶠ v in cofinite, IsUnramified v (total F)
  grade : ∃ᶠ σ in l, Grade σ fun g => ∑' U, ‖thetaSum (F U) g‖ₑ

def periods (i : Bool) (F : ι → Mat n (n + 1) E → ℂ) (h : GA (n + 1) E) (f : GA n E → ℂ) (u : ℝ) : ℂ := ∑' U, period f (thetaSum (sect i (F U) h)) u

def Cancels (F F' : ι → Mat n (n + 1) E → ℂ) : Prop := ∀ f, IsCusp f → Decays f → ∀ i h u, periods i F h f u + periods i F' h f u = 0

namespace Grade

variable {a b : GA n E → ℝ≥0∞}

theorem mono (h : Grade σ b) (l : ∀ g, a g ≤ b g) : Grade σ a := have ⟨K, C, p, h⟩ := h; ⟨K, C, p, fun g => (l g).trans (h g)⟩

theorem add (h : Grade σ a) (k : Grade σ b) : Grade σ fun g => a g + b g := by
  obtain ⟨K, C, p, h⟩ := h
  obtain ⟨L, D, q, k⟩ := k
  refine ⟨max K L, C + D, by positivity, fun g => (add_le_add (h g) (k g)).trans ?_⟩
  have := one_le_height g
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]; gcongr <;> simp

theorem weight (h : Grade τ a) {w : ℝ → ℝ} {B : ℝ} (q : 0 ≤ B) (l : ∀ d, w d * exp (-τ * d) ≤ B * exp (-σ * d)) : Grade σ fun g => .ofReal (w (detPos g)) * a g := by
  obtain ⟨K, C, p, h⟩ := h
  refine ⟨K, C * B, by positivity, fun g => ?_⟩
  have := height_pos g
  dsimp only
  grw [h, ← ENNReal.ofReal_mul' (by positivity), mul_assoc C B, ← l]; apply le_of_eq; congr 1; ring

theorem site [NeZero n] {a : GA (n + 1) E → ℝ≥0∞} (g : Grade σ a) (c : IsCompact C) : ∀ᶠ K : ℕ in atTop, ∃ B ≥ 0, ∀ i t, ∀ h ∈ C, ∀ (x : ℂ) A,
    height (point t) ^ K * ‖x‖ ≤ A → ‖x‖ₑ * a (above i t * h) ≤ .ofReal (A * B * exp (σ * ((n + 1) / n) * t.1)) := by
  obtain ⟨L, D, p, g⟩ := g
  obtain ⟨K, B, q, b⟩ := height_parabolic_mul c
  obtain ⟨T, s⟩ := c.bddAbove_image (continuous_detPos.const_mul (-σ)).continuousOn
  refine (eventually_ge_atTop (K * L)).mono fun M m => ⟨D * exp T * B ^ L, by positivity, fun i t h o x A l => ?_⟩
  have e : height (above i t * h) ≤ B * height (point t) ^ K := by rw [above, mul_assoc, height_scale_mul, height_point]; exact b _ _ _ h o
  have r : -σ * detPos (above i t * h) ≤ T + σ * ((n + 1) / n) * t.1 := by rw [detPos_mul, detPos_above]; linarith [s ⟨h, o, rfl⟩]
  have := height_pos (above i t * h); have := one_le_height (point t)
  grw [g, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← l, e, r, ← pow_le_pow_right₀ this m, Real.exp_add]
  apply le_of_eq; congr 1; ring

end Grade

theorem thetaSum_dual {a b} {Φ : Mat a b E → ℂ} (h : IsBruhat Φ) (g) : thetaSum (tilde Φ) g = power (-a) g * thetaSum Φ (dual g) := by
  rw [thetaSum_tilde h, power_dual, ← mul_assoc, ← power_add]; simp

theorem IsHalf.dual (a : IsHalf l F) (t : Tendsto (fun σ : ℝ => -n + -σ) l l') : IsHalf l' fun U => tilde (F U) := by
  have e : total (fun U => tilde (F U)) = fun g => power (-n) g * total F (Cusp.dual g) := by ext; simp only [total, thetaSum_dual (a.1 _), tsum_mul_left]
  refine ⟨fun U => bruhat_tilde (a.1 U), e ▸ (continuous_power _).mul (a.2.comp continuous_dual), a.3.mono fun v u k m g => ?_, t.frequently (a.4.mono ?_)⟩
  · simp only [e, map_mul, dual_matrixAt, u _ (dual_mem_maximalCompact m), power_mul, power_matrixAt m, mul_one]
  rintro σ ⟨K, C, p, h⟩
  obtain ⟨B, b⟩ := height_dual (n + 1) E
  refine ⟨(n + 1) * K, C * |B| ^ K, by positivity, fun g => ?_⟩
  have := height_pos g; have := height_pos (Cusp.dual g)
  simp only [thetaSum_dual (a.1 _), enorm_mul, ENNReal.tsum_mul_left] at h ⊢
  grw [h, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), (b g).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)), norm_power]
  rw [detPos_dual, neg_add, add_mul, Real.exp_add, pow_mul, mul_pow]; apply le_of_eq; congr 1; simp; ring

theorem tsum_integral {Y : Type} [MeasurableSpace Y] [Countable ι] {μ : Measure Y} {w : Y → ℂ} {G : ι → Y → ℂ} (k : Measurable w) (m : ∀ U, Measurable (G U))
    (fin : ∫⁻ y, ‖w y‖ₑ * ∑' U, ‖G U y‖ₑ ∂μ < ⊤) : ∑' U, ∫ y, w y * G U y ∂μ = ∫ y, w y * ∑' U, G U y ∂μ := by
  simp only [← tsum_mul_left]
  refine (integral_tsum (fun U => (k.mul (m U)).aestronglyMeasurable) ?_).symm
  rw [← lintegral_tsum (by fun_prop)]
  simpa only [Pi.mul_apply, enorm_mul, ENNReal.tsum_mul_left] using fin.ne

variable [NeZero n]

theorem periods_dual (b : ∀ U, IsBruhat (F U)) (c : IsCusp f) (i h) (u : ℝ) : periods i F h f u =
    Complex.exp (-n * u) * (power (-n) h * periods (!i) (fun U => tilde (F U)) (dual h) (fun g => f (dual g)) (-u)) := by
  simp only [periods, period_tilde (bruhat_sect (b _) i h) c, funext (tilde_sect (b _) i h), period_const_mul, tsum_mul_left]

theorem Cancels.dual (z : Cancels F F') (a : ∀ U, IsBruhat (F U)) (b : ∀ U, IsBruhat (F' U)) : Cancels (fun U => tilde (F' U)) fun U => tilde (F U) := fun f c d i h u => by
  simpa [periods_dual a c.dual, periods_dual b c.dual, ← mul_add, power_ne_zero, add_comm] using z _ c.dual d.dual (!i) (Cusp.dual h) (-u)

theorem IsHalf.lt_top (a : IsHalf l F) (d : Decays f) (i h u) : ∫⁻ p, ‖f (point (u, p))‖ₑ * ∑' U, ‖thetaSum (F U) (above i (u, p) * h)‖ₑ ∂fibre n E < ⊤ :=
  have ⟨_, g⟩ := a.grade.exists; have ⟨K, _, _, b⟩ := (g.site isCompact_singleton).exists; have ⟨A, d⟩ := d K
  (lintegral_mono fun p => b i (u, p) h rfl _ A (d _)).trans_lt (by dsimp only; exact lintegral_const_lt_top ENNReal.ofReal_ne_top)

variable [Countable ι]

theorem IsHalf.integrable (a : IsHalf l F) (c : IsCusp f) (d : Decays f) (i h u) : Integrable (fun p => f (point (u, p)) * total F (above i (u, p) * h)) (fibre n E) :=
  have := c.1.measurable
  Edge.integrable_tsum (by fun_prop) (fun U => (mild_thetaSum (a.1 U).rapid).1.measurable.comp (by fun_prop)) (a.lt_top d i h u)

variable (two : 2 ≤ n)
include two

theorem IsHalf.periods_eq (a : IsHalf l F) (c : IsCusp f) (d : Decays f) (i h) : periods i F h f = average i (total F) h f := by
  ext u
  have := c.1.measurable
  simp only [periods, period_sect two (a.1 _) c d, average, tsum_mul_left]
  exact congrArg _ (tsum_integral (by fun_prop) (fun U => (mild_thetaSum (a.1 U).rapid).1.measurable.comp (by fun_prop)) (a.lt_top d i h u))

theorem cancels (a : IsHalf l F) (a' : IsHalf l' F') (b : IsHalf l Z) (b' : IsHalf l' Z')
    (e : ∀ g, total F g + total F' g = -detPos g * (total Z g + total Z' g)) : Cancels F F' ∧ Cancels Z Z' := by
  have key {f} (c : IsCusp f) (d : Decays f) (i h) (u : ℝ) :
      periods i F h f u + periods i F' h f u = ((n + 1) / n * u - detPos h) * (periods i Z h f u + periods i Z' h f u) := by
    simp only [a.periods_eq two c d, a'.periods_eq two c d, b.periods_eq two c d, b'.periods_eq two c d, average, ← mul_add,
      ← integral_add (a.integrable c d i h u) (a'.integrable c d i h u), ← integral_add (b.integrable c d i h u) (b'.integrable c d i h u), e, detPos_mul, detPos_above]
    simp only [mul_left_comm (f _), integral_const_mul]; push_cast; ring
  have z : Cancels Z Z' := fun f c d i h u => by
    have p := key c d i (corner (.last n) (dilate E 1) * h) u
    have q := key c d i h u
    simp only [periods, period_corner, tsum_mul_left, detPos_mul, detPos_corner] at p q ⊢
    apply mul_left_cancel₀ (Complex.exp_ne_zero (-(i.toNat * (n * (finrank ℚ E * (1 : ℝ))))))
    apply mul_left_cancel₀ (show (finrank ℚ E : ℂ) ≠ 0 from mod_cast Module.finrank_pos.ne')
    rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast] at p; rw [Complex.ofReal_one] at p ⊢
    linear_combination Complex.exp (-(i.toNat * (n * (finrank ℚ E * 1)))) * q - p
  exact ⟨fun f c d i h u => by rw [key c d, z f c d, mul_zero], z⟩

theorem Cancels.exists_glue (z : Cancels F F') (a : IsHalf atBot F) (b : IsHalf atTop F') : ∃ Θ : GA (n + 1) E → ℂ, Continuous Θ ∧ (∀ σ, Grade σ (‖Θ ·‖ₑ)) ∧
    ∀ f, IsCusp f → Decays f → ∀ i h, average i Θ h f = periods i F h f := by
  obtain ⟨χ, p, q, r⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Ici (a := (0 : ℝ))) (isClosed_Iic (a := -1)) (by simp)
  have k := Complex.continuous_ofReal.comp (χ.continuous.comp (continuous_detPos (n := n + 1) (E := E)))
  refine ⟨fun g => χ (detPos g) * total F g - (1 - χ (detPos g)) * total F' g, (k.mul a.2).sub ((continuous_const.sub k).mul b.2), fun σ => ?_, fun f c d i h => funext fun u => ?_⟩
  · obtain ⟨s, l, a⟩ := frequently_atBot.1 a.grade σ
    obtain ⟨t, m, b⟩ := frequently_atTop.1 b.grade σ
    refine ((a.weight (w := χ) zero_le_one fun d => ?_).add (b.weight (w := (1 - χ ·)) (Real.exp_nonneg (t - σ)) fun d => ?_)).mono fun g => ?_
    · obtain o | o := le_total 0 d
      · simp [p o, Real.exp_nonneg]
      · gcongr ?_ * exp ?_; exacts [(r d).2, by nlinarith]
    · obtain o | o := le_total d (-1)
      · simp only [q o, Pi.one_apply, sub_self, zero_mul]; positivity
      · grw [← (r d).1, sub_zero, one_mul, ← Real.exp_add]; gcongr; nlinarith
    · refine enorm_sub_le.trans (add_le_add ?_ ?_) <;> rw [enorm_mul] <;> refine mul_le_mul' ?_ enorm_tsum_le_tsum_enorm
      · rw [← ofReal_norm, Complex.norm_of_nonneg (r _).1]
      · rw [← ofReal_norm, ← Complex.norm_of_nonneg (sub_nonneg.2 (r _).2)]; simp
  · have := z f c d i h u
    simp only [a.periods_eq two c d, b.periods_eq two c d, average, detPos_mul, detPos_above, mul_sub (f _), mul_left_comm (f _)] at this ⊢
    rw [integral_sub ((a.integrable c d i h u).const_mul _) ((b.integrable c d i h u).const_mul _), integral_const_mul, integral_const_mul]
    linear_combination (χ (-((n + 1) / n * u) + detPos h) - 1) * this

end Grand.Jacquet
