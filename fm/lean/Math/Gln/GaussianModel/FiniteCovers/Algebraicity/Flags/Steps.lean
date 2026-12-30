import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.DifferenceLaw

noncomputable section
namespace FiniteCoverTheory.Flags
open GaussianFoundations MeasureTheory Filter Topology Set

variable {L M : Type*} [CompleteLattice L] [RankLattice L] [CompleteSpace L] [CompleteLattice M] [RankLattice M] [CompleteSpace M]
  {g : ℝ → L} {a b c t : ℝ} {y z : GaussianFoundations.Flag L}

theorem clip_apply₂ (y : GaussianFoundations.Flag L) (a b t : ℝ) : clip y a b t = if t ≤ a then ⊤ else if t ≤ b then y t else ⊥ :=
  clip_apply_eq_ite y a b t
theorem step_eq_top (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (ht : t ≤ a) : y t = ⊤ :=
  InCap.cut_top h ht
theorem step_eq_bot (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (ht : b < t) : y t = ⊥ :=
  InCap.cut_bot h ht
theorem inf_apply_le_add_apply (y z : GaussianFoundations.Flag L) (a b : ℝ) : y a ⊓ z b ≤ (y + z) (a + b) :=
  Flag.add_le_iff.1 le_rfl a b
theorem gap_eq_integral (y z : GaussianFoundations.Flag L) : Flag.excess y z 0 = ∫ t, exc (y t) (z t) :=
  (integral_gap_cut y z).symm
theorem d1_eq_integral (y z : GaussianFoundations.Flag L) : dist₁ y z = ∫ t, dist (y t) (z t) :=
  (integral_dist_cut y z).symm

theorem measurable_cut (y : GaussianFoundations.Flag L) : StronglyMeasurable y := by
  have pos (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
  refine stronglyMeasurable_of_tendsto atTop (f := fun (n : ℕ) (t : ℝ) => y (⌊t * (n + 1)⌋ / (n + 1))) (fun n => ?_) (tendsto_pi_nhds.2 fun t => ?_)
  · exact (StronglyMeasurable.of_discrete (f := fun k : ℤ => y (k / (n + 1)))).comp_measurable (Int.measurable_floor.comp (by fun_prop))
  · have up (n : ℕ) : (⌊t * (n + 1)⌋ : ℝ) / (n + 1) ≤ t := (div_le_iff₀ (pos n)).2 (Int.floor_le _)
    have low (n : ℕ) : t - 1 / (n + 1) ≤ (⌊t * (n + 1)⌋ : ℝ) / (n + 1) := by
      rw [le_div_iff₀ (pos n), sub_mul, one_div_mul_cancel (pos n).ne']
      exact (Int.sub_one_lt_floor _).le
    refine (y.tendsto_left t).comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall up⟩)
    have lim : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t - 0)) := tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds low up

theorem ind_top : Flag.ind (⊤ : L) = Flag.const 1 := by
  ext t
  rw [Flag.ind_apply, Flag.const_apply]
  split_ifs with p q
  exacts [rfl, absurd (p.trans zero_le_one) q, rfl, rfl]
theorem ind_bot : Flag.ind (⊥ : L) = 0 := by
  ext t
  rw [Flag.ind_apply, Flag.zero_apply, ite_self]
theorem ind_inf (X Y : L) : Flag.ind (X ⊓ Y) = Flag.ind X ⊓ Flag.ind Y := by
  ext t
  simp only [Flag.inf_apply, Flag.ind_apply]
  split_ifs <;> simp
theorem ind_sup (X Y : L) : Flag.ind (X ⊔ Y) = Flag.ind X ⊔ Flag.ind Y := by
  ext t
  simp only [Flag.sup_apply, Flag.ind_apply]
  split_ifs <;> simp
theorem ind_mono : Monotone (Flag.ind : L → _) := by
  intro X Y l
  refine Flag.le_def.2 fun t => ?_
  rw [Flag.ind_apply, Flag.ind_apply]
  split_ifs
  exacts [le_rfl, l, le_rfl]
@[fun_prop] theorem continuous_ind : Continuous (Flag.ind : L → _) := by
  refine continuous_iff_continuousAt.2 fun X => tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [dist_eq_d2, Flag.d2_ind]
  simpa using ((continuous_id.dist (continuous_const (y := X))).sqrt).tendsto X

theorem tendsto_clip_shift_smul_indicator (y : GaussianFoundations.Flag L) (t : ℝ) : Tendsto (fun k : ℝ => clip (Flag.shift (k • y) (1 - k * t)) 0 1) atTop (𝓝 (Flag.ind (y t))) := by
  have cap (X : L) : Flag.ind X ∈ Icc (Flag.const 0) (Flag.const 1) := ⟨ind_bot.ge.trans (ind_mono bot_le), (ind_mono le_top).trans ind_top.le⟩
  have near : Tendsto (fun k : ℝ => t - k⁻¹) atTop (𝓝[≤] t) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using tendsto_inv_atTop_zero.const_sub t, (eventually_gt_atTop 0).mono fun k p => sub_le_self t (inv_pos.2 p).le⟩
  have lim := ((Flag.tendsto_rk ((y.tendsto_left t).comp near)).sub_const (rk (y t))).sqrt
  rw [sub_self, Real.sqrt_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_gt_atTop 0).mono fun k p => ?_) lim)
  have e (s : ℝ) : (s - (1 - k * t)) / k = t - (1 - s) * k⁻¹ := by field_simp; ring
  have q := inv_pos.2 p
  have low : Flag.ind (y t) ≤ clip (Flag.shift (k • y) (1 - k * t)) 0 1 := Flag.le_def.2 fun s => by
    rw [Flag.ind_apply, clip_apply_eq_ite, Flag.shift_apply, Flag.smul_apply _ p, e]
    split_ifs with u v
    exacts [le_rfl, y.step_le (by nlinarith), le_rfl]
  have up : clip (Flag.shift (k • y) (1 - k * t)) 0 1 ≤ Flag.ind (y (t - k⁻¹)) := Flag.le_def.2 fun s => by
    rw [Flag.ind_apply, clip_apply_eq_ite, Flag.shift_apply, Flag.smul_apply _ p, e]
    split_ifs with u v
    exacts [le_rfl, y.step_le (by nlinarith), le_rfl]
  have d := Flag.d2_sq_le_dist (inCap_iff_val.1 (cap (y t))) (inCap_iff_val.1 (clip_mem_Icc_const (Flag.shift (k • y) (1 - k * t)) zero_le_one))
  have m := Flag.mean_mono up
  rw [Flag.dist_of_le low, Flag.mean_ind] at d
  rw [Flag.mean_ind] at m
  rw [dist_eq_d2, Flag.d2_comm]
  exact Real.le_sqrt_of_sq_le (by simp only [Function.comp] at *; linarith)

private theorem between {f : ℝ → ℝ} {u v : ℝ} (h : Flag.Integrates (fun t => f t - if t ≤ 0 then u else 0) v) (hab : a ≤ b)
    (l : ∀ t ≤ a, f t = u) (r : ∀ t > b, f t = 0) : v = a * u + ∫ t in a..b, f t := by
  have k := Flag.integrates_layers (P := Measure.dirac ()) (X := fun _ => a) (f := fun _ => u) measurable_const measurable_const
    (integrable_const _) (integrable_const _)
  have e := ((h.sub k).on (S := Ioc a b) (g := f) measurableSet_Ioc fun t => by
    by_cases p : t ≤ a
    · simp [p, l t p]
    · by_cases q : t ≤ b
      · simp [p, indicator_of_mem (show t ∈ Ioc a b from ⟨not_le.1 p, q⟩)]
      · simp [p, q, r t (not_le.1 q)]).2
  rw [intervalIntegral.integral_of_le hab, e, integral_dirac]
  ring

theorem len_eq_integral (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (hab : a ≤ b) : Flag.mean y = a * rk (⊤ : L) + ∫ t in a..b, rk (y t) :=
  between y.integrates_mean hab (fun _ p => congrArg rk (step_eq_top h p)) fun _ p => by rw [step_eq_bot h p, rk_eq_zero]

theorem integrates_layers (y z : GaussianFoundations.Flag L) :
    Flag.Integrates (fun t => Flag.pair (Flag.ind (y t)) z - if t ≤ 0 then Flag.mean z else 0) (Flag.pair y z) :=
  (z.integrates_pair y).congr (fun t => by rw [Flag.pair_comm, Flag.pair_ind]) (Flag.pair_comm ..)

theorem pair_eq_integral (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (hab : a ≤ b) (z : GaussianFoundations.Flag L) :
    Flag.pair y z = a * Flag.mean z + ∫ t in a..b, Flag.pair (Flag.ind (y t)) z := by
  refine between (integrates_layers y z) hab (fun t p => ?_) fun t p => ?_
  · rw [step_eq_top h p, ind_top, Flag.pair_const_left, one_mul]
  · rw [step_eq_bot h p, ind_bot, Flag.pair_zero_left]

theorem pair_indic (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (hab : a ≤ b) (X : L) :
    Flag.pair (Flag.ind X) y = a * rk X + ∫ t in a..b, rk (X ⊓ y t) := by
  rw [Flag.pair_comm, pair_eq_integral h hab, Flag.mean_ind]
  simp only [pair_ind, inf_comm X]

structure Steps {V : Type*} [PartialOrder V] [BoundedOrder V] (a b : ℝ) (g : ℝ → V) : Prop where
  anti : Antitone g
  top : ∀ t < a, g t = ⊤
  bot : ∀ t > b, g t = ⊥

namespace Steps
variable (h : Steps a b g)
include h
theorem tame : Flag.Tame g :=
  .of_bounded h.anti (h.top (a - 1) (sub_one_lt a)) (h.bot (b + 1) (lt_add_one b))
theorem le_step (t : ℝ) : g t ≤ Flag.reg g h.tame t :=
  Flag.le_reg _ t
theorem step_le {s : ℝ} (hs : s < t) : Flag.reg g h.tame t ≤ g s :=
  Flag.reg_le _ hs
theorem step_eq (t : ℝ) : Flag.reg g h.tame t = ⨅ s < t, g s :=
  le_antisymm (le_iInf₂ fun _ => h.step_le) (le_cut_of_forall_lt fun s p => (iInf₂_le s p).trans (h.le_step s))
theorem ae_eq : ∀ᵐ t, Flag.reg g h.tame t = g t :=
  Flag.reg_ae _
theorem inCap : Flag.reg g h.tame ∈ Set.Icc (Flag.const a) (Flag.const b) := by
  refine ⟨anchor_le_iff.2 (top_unique (le_cut_of_forall_lt fun s p => (h.top s p).ge.trans (h.le_step s))), le_anchor_iff.2 fun t p => ?_⟩
  obtain ⟨s, u, v⟩ := exists_between p
  exact bot_unique ((h.step_le v).trans (h.bot s u).le)
end Steps

end FiniteCoverTheory.Flags
