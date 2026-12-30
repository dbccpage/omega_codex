import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open MeasureTheory Module Filter Topology
open scoped Classical Pointwise

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def IsHomogeneousFamily (n : ℕ) (F : ℝ → V → ℝ) : Prop :=
  (∀ (s t : ℝ) (x : V), 0 < t → F s (t • x) = t ^ (-((n : ℝ) * s)) * F s x) ∧
  (∃ C : NNReal, ∀ s ∈ Set.Icc (1 : ℝ) 2, LipschitzOnWith C (F s) {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4}) ∧
  (∀ x, ContinuousOn (fun s => F s x) (Set.Icc 1 2))

def outsideUnitBall (F : ℝ → V → ℝ) (s : ℝ) : V → ℝ := {x | 1 ≤ ‖x‖}.indicator (F s)

def dyadicShell : Set V := {x | 1 ≤ ‖x‖ ∧ ‖x‖ < 2}

section
variable {n : ℕ} {F : ℝ → V → ℝ}

theorem IsHomogeneousFamily.exists_bound_shell (hF : IsHomogeneousFamily n F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ x : V, 1 ≤ ‖x‖ → ‖x‖ ≤ 4 → |F s x| ≤ M := by
  obtain ⟨C, hC⟩ := hF.2.1
  by_cases he : ∃ x : V, 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4
  · obtain ⟨x₁, h₁, h₁'⟩ := he
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.2.2 x₁)
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 1 (by norm_num))
    refine ⟨B + C * 8, by positivity, fun s hs x hx hx' => ?_⟩
    have h := (hC s hs).dist_le_mul x ⟨hx, hx'⟩ x₁ ⟨h₁, h₁'⟩
    rw [Real.dist_eq, dist_eq_norm] at h
    have h2 : ‖x - x₁‖ ≤ 8 := (norm_sub_le _ _).trans (by linarith)
    have h3 : |F s x₁| ≤ B := by simpa [Real.norm_eq_abs] using hB s hs
    have h4 := mul_le_mul_of_nonneg_left h2 C.coe_nonneg
    have h5 := abs_sub_abs_le_abs_sub (F s x) (F s x₁)
    linarith
  · exact ⟨0, le_rfl, fun s _ x hx hx' => absurd ⟨x, hx, hx'⟩ he⟩

theorem IsHomogeneousFamily.exists_abs_le_rpow (hF : IsHomogeneousFamily n F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ x : V, 1 ≤ ‖x‖ →
      |F s x| ≤ M * ‖x‖ ^ (-((n : ℝ) * s)) := by
  obtain ⟨M, hM0, hM⟩ := IsHomogeneousFamily.exists_bound_shell hF
  refine ⟨M, hM0, fun s hs x hx => ?_⟩
  have hp : 0 < ‖x‖ := by linarith
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  have e : F s x = ‖x‖ ^ (-((n : ℝ) * s)) * F s (‖x‖⁻¹ • x) := by
    rw [← hF.1 s ‖x‖ _ hp, smul_inv_smul₀ hp.ne']
  rw [e, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM s hs _ hu.ge (by linarith)) (Real.rpow_pos_of_pos hp _).le

theorem IsHomogeneousFamily.exists_abs_outsideUnitBall_le (hF : IsHomogeneousFamily n F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ x : V, |outsideUnitBall F s x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := IsHomogeneousFamily.exists_abs_le_rpow hF
  refine ⟨M, hM0, fun s hs x => ?_⟩
  by_cases hx : 1 ≤ ‖x‖
  · have : (0 : ℝ) ≤ (n : ℝ) * s := mul_nonneg n.cast_nonneg (by linarith [hs.1])
    rw [outsideUnitBall, Set.indicator_of_mem (show x ∈ {x : V | 1 ≤ ‖x‖} from hx)]
    exact (hM s hs x hx).trans
      (mul_le_of_le_one_right hM0 (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)))
  · rw [outsideUnitBall, Set.indicator_of_notMem (show x ∉ {x : V | 1 ≤ ‖x‖} from hx), abs_zero]
    exact hM0

theorem IsHomogeneousFamily.continuousOn (hF : IsHomogeneousFamily n F) {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    ContinuousOn (F s) {x | 1 ≤ ‖x‖} := by
  obtain ⟨C, hC⟩ := hF.2.1
  have hne : ∀ x ∈ {x : V | 1 ≤ ‖x‖}, ‖x‖ ≠ 0 := fun x hx => (lt_of_lt_of_le one_pos hx).ne'
  have c₁ : ContinuousOn (fun x : V => ‖x‖ ^ (-((n : ℝ) * s))) {x | 1 ≤ ‖x‖} :=
    continuous_norm.continuousOn.rpow_const fun x hx => Or.inl (hne x hx)
  have c₂ : ContinuousOn (fun x : V => ‖x‖⁻¹ • x) {x | 1 ≤ ‖x‖} :=
    (continuous_norm.continuousOn.inv₀ hne).smul continuousOn_id
  have c₃ : ContinuousOn (fun x : V => F s (‖x‖⁻¹ • x)) {x | 1 ≤ ‖x‖} := by
    refine (hC s hs).continuousOn.comp c₂ fun x hx => ?_
    have : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x hx)]
    exact ⟨this.ge, by linarith⟩
  refine (c₁.mul c₃).congr fun x hx => ?_
  show F s x = ‖x‖ ^ (-((n : ℝ) * s)) * F s (‖x‖⁻¹ • x)
  rw [← hF.1 s ‖x‖ _ (lt_of_lt_of_le one_pos hx), smul_inv_smul₀ (hne x hx)]

theorem IsHomogeneousFamily.exists_abs_sub_le (hF : IsHomogeneousFamily n F) (d : ℝ) :
    ∃ C R : ℝ, 2 ≤ R ∧ ∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ y u : V, ‖u‖ ≤ d → R ≤ ‖y‖ →
      1 ≤ ‖y + u‖ ∧ |F s y - F s (y + u)| ≤ C * ‖y‖ ^ (-((n : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := hF.2.1
  refine ⟨C * |d| * ((1 : ℝ) / 2) ^ (-((n : ℝ) + 1)), 2 * max |d| 1,
    by linarith [le_max_right |d| 1], fun s hs y u hu hy => ?_⟩
  set t := ‖y‖ / 2 with ht
  have ht1 : 1 ≤ t := by linarith [le_max_right |d| 1]
  have htd : |d| ≤ t := by linarith [le_max_left |d| 1]
  have htp : 0 < t := by linarith
  have hud : ‖u‖ ≤ |d| := hu.trans (le_abs_self d)
  have hlo : t ≤ ‖y + u‖ := by
    have h := norm_sub_le (y + u) u
    rw [add_sub_cancel_right] at h
    linarith
  have hhi : ‖y + u‖ ≤ 4 * t := by linarith [norm_add_le y u]
  refine ⟨by linarith, ?_⟩
  have hnorm : ∀ z : V, ‖t⁻¹ • z‖ = ‖z‖ / t := fun z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg htp.le, div_eq_inv_mul]
  have hmem : ∀ z : V, t ≤ ‖z‖ → ‖z‖ ≤ 4 * t → t⁻¹ • z ∈ {x : V | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4} :=
    fun z h1 h2 => ⟨by rw [hnorm, le_div_iff₀ htp]; linarith, by rw [hnorm, div_le_iff₀ htp]; linarith⟩
  have hL := (hC s hs).dist_le_mul _ (hmem y (by linarith) (by linarith)) _ (hmem (y + u) hlo hhi)
  rw [Real.dist_eq, dist_eq_norm] at hL
  have hdiff : ‖t⁻¹ • y - t⁻¹ • (y + u)‖ ≤ |d| * t ^ (-1 : ℝ) := by
    rw [← smul_sub, hnorm, show y - (y + u) = -u by abel, norm_neg, Real.rpow_neg_one,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hud (inv_nonneg.2 htp.le)
  have exists_pow_mul_mem₂ : ∀ z : V, F s z = t ^ (-((n : ℝ) * s)) * F s (t⁻¹ • z) := fun z => by
    rw [← hF.1 s t _ htp, smul_inv_smul₀ htp.ne']
  rw [exists_pow_mul_mem₂ y, exists_pow_mul_mem₂ (y + u), ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htp _)]
  have hexp : t ^ (-((n : ℝ) * s)) ≤ t ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by
      have := mul_le_mul_of_nonneg_left hs.1 (n.cast_nonneg (α := ℝ))
      linarith)
  calc t ^ (-((n : ℝ) * s)) * |F s (t⁻¹ • y) - F s (t⁻¹ • (y + u))|
      ≤ t ^ (-(n : ℝ)) * ((C : ℝ) * (|d| * t ^ (-1 : ℝ))) :=
        mul_le_mul hexp (hL.trans (mul_le_mul_of_nonneg_left hdiff C.coe_nonneg)) (abs_nonneg _)
          (Real.rpow_pos_of_pos htp _).le
    _ = C * |d| * (t ^ (-(n : ℝ)) * t ^ (-1 : ℝ)) := by ring
    _ = C * |d| * ((1 / 2) * ‖y‖) ^ (-((n : ℝ) + 1)) := by
        rw [← Real.rpow_add htp, neg_add, ht, one_div, inv_mul_eq_div]
    _ = _ := by rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]; ring

variable [MeasurableSpace V] [BorelSpace V]

omit [NormedSpace ℝ V] in
theorem measurableSet_one_le_norm : MeasurableSet {x : V | 1 ≤ ‖x‖} :=
  measurableSet_le measurable_const measurable_norm

omit [NormedSpace ℝ V] in
theorem measurableSet_dyadicShell : MeasurableSet (dyadicShell : Set V) :=
  measurableSet_one_le_norm.inter (measurableSet_lt measurable_norm measurable_const)

variable [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] in
theorem IsHomogeneousFamily.aestronglyMeasurable_outsideUnitBall (hF : IsHomogeneousFamily n F) {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    AEStronglyMeasurable (outsideUnitBall F s) μ :=
  (aestronglyMeasurable_indicator_iff measurableSet_one_le_norm).2
    ((IsHomogeneousFamily.continuousOn hF hs).aestronglyMeasurable measurableSet_one_le_norm)

theorem IsHomogeneousFamily.integrable_outsideUnitBall (hn : finrank ℝ V = n) (hn0 : 0 < n) (hF : IsHomogeneousFamily n F) {s : ℝ}
    (hs : s ∈ Set.Ioo (1 : ℝ) 2) : Integrable (outsideUnitBall F s) μ := by
  obtain ⟨M, hM0, hM⟩ := IsHomogeneousFamily.exists_abs_le_rpow hF
  have hns : (finrank ℝ V : ℝ) < (n : ℝ) * s := by
    rw [hn]; exact lt_mul_of_one_lt_right (by exact_mod_cast hn0) hs.1
  refine ((integrable_one_add_norm (μ := μ) hns).const_mul (M * (2 : ℝ) ^ ((n : ℝ) * s))).mono'
    (IsHomogeneousFamily.aestronglyMeasurable_outsideUnitBall μ hF ⟨hs.1.le, hs.2.le⟩) (ae_of_all _ fun x => ?_)
  by_cases hx : 1 ≤ ‖x‖
  · rw [outsideUnitBall, Set.indicator_of_mem (show x ∈ {x : V | 1 ≤ ‖x‖} from hx), Real.norm_eq_abs]
    refine (hM s ⟨hs.1.le, hs.2.le⟩ x hx).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have hp : (0 : ℝ) < ‖x‖ := by linarith
    calc ‖x‖ ^ (-((n : ℝ) * s)) = (2 : ℝ) ^ ((n : ℝ) * s) * (2 * ‖x‖) ^ (-((n : ℝ) * s)) := by
          rw [Real.mul_rpow (by norm_num) hp.le, ← mul_assoc, ← Real.rpow_add two_pos]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
          (by have := mul_nonneg (n.cast_nonneg (α := ℝ)) (show (0:ℝ) ≤ s by linarith [hs.1]); linarith))
          (Real.rpow_pos_of_pos two_pos _).le
  · rw [outsideUnitBall, Set.indicator_of_notMem (show x ∉ {x : V | 1 ≤ ‖x‖} from hx), norm_zero]
    exact mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg two_pos.le _))
      (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)

theorem IsHomogeneousFamily.mul_integral_eq_setIntegral (hn : finrank ℝ V = n) (hn0 : 0 < n) (hF : IsHomogeneousFamily n F) {s : ℝ}
    (hs : s ∈ Set.Ioo (1 : ℝ) 2) :
    (1 - (2 : ℝ) ^ ((n : ℝ) - n * s)) * ∫ x, outsideUnitBall F s x ∂μ = ∫ x in dyadicShell, F s x ∂μ := by
  have hI := IsHomogeneousFamily.integrable_outsideUnitBall μ hn hn0 hF hs
  let c : ℝ := (2 : ℝ) ^ (-((n : ℝ) * s))
  have key : ∀ x : V, (dyadicShell : Set V).indicator (F s) x
      = outsideUnitBall F s x - c * outsideUnitBall F s ((2 : ℝ)⁻¹ • x) := by
    intro x
    have hnorm : ‖(2 : ℝ)⁻¹ • x‖ = ‖x‖ / 2 := by rw [norm_smul]; norm_num; ring
    by_cases h1 : 1 ≤ ‖x‖
    · by_cases h2 : ‖x‖ < 2
      · simp [outsideUnitBall, dyadicShell, Set.indicator, h1, h2, hnorm, show ¬ 1 ≤ ‖x‖ / 2 by linarith]
      · have e : c * F s ((2 : ℝ)⁻¹ • x) = F s x := by
          show (2 : ℝ) ^ (-((n : ℝ) * s)) * F s ((2 : ℝ)⁻¹ • x) = F s x
          rw [← hF.1 s 2 _ two_pos, smul_inv_smul₀ two_ne_zero]
        simp [outsideUnitBall, dyadicShell, Set.indicator, h1, h2, hnorm, show 1 ≤ ‖x‖ / 2 by linarith, e]
    · simp [outsideUnitBall, dyadicShell, Set.indicator, h1, hnorm, show ¬ 1 ≤ ‖x‖ / 2 by linarith]
  rw [← integral_indicator measurableSet_dyadicShell, integral_congr_ae (ae_of_all μ key),
    integral_sub hI ((hI.comp_smul (inv_ne_zero two_ne_zero)).const_mul c), integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg μ _ zero_le_two, hn, smul_eq_mul]
  show _ = _ - (2 : ℝ) ^ (-((n : ℝ) * s)) * _
  rw [show (n : ℝ) - n * s = -((n : ℝ) * s) + n by ring, Real.rpow_add two_pos, Real.rpow_natCast]
  ring

theorem IsHomogeneousFamily.exists_tendsto_sub_one_mul_integral (hn : finrank ℝ V = n) (hn0 : 0 < n) (hF : IsHomogeneousFamily n F) :
    ∃ κ : ℝ, Tendsto (fun s => (s - 1) * ∫ x, outsideUnitBall F s x ∂μ) (𝓝[>] 1) (𝓝 κ) := by
  obtain ⟨M, _, hM⟩ := IsHomogeneousFamily.exists_bound_shell hF
  have : IsFiniteMeasure (μ.restrict (dyadicShell : Set V)) :=
    isFiniteMeasure_restrict.2 (lt_of_le_of_lt (measure_mono (fun x hx =>
      mem_closedBall_zero_iff.2 hx.2.le)) measure_closedBall_lt_top).ne
  have hc : ContinuousOn (fun s => ∫ x in dyadicShell, F s x ∂μ) (Set.Icc 1 2) :=
    continuousOn_of_dominated (bound := fun _ => M)
      (fun s hs => ((IsHomogeneousFamily.continuousOn hF hs).mono fun _ hx => hx.1).aestronglyMeasurable measurableSet_dyadicShell)
      (fun s hs => ae_restrict_of_forall_mem measurableSet_dyadicShell fun x hx => by
        rw [Real.norm_eq_abs]; exact hM s hs x hx.1 (by linarith [hx.2]))
      (integrable_const M) (ae_of_all _ fun x => hF.2.2 x)
  have hA : Tendsto (fun s => ∫ x in dyadicShell, F s x ∂μ) (𝓝[>] 1) (𝓝 (∫ x in dyadicShell, F 1 x ∂μ)) :=
    ((hc 1 (by norm_num)).mono Set.Ioo_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_Ioo_eq_nhdsGT (show (1 : ℝ) < 2 by norm_num)).ge
  have hd : HasDerivAt (fun s : ℝ => 1 - (2 : ℝ) ^ ((n : ℝ) - n * s)) ((n : ℝ) * Real.log 2) 1 := by
    have h := ((((hasDerivAt_id (1 : ℝ)).const_mul (n : ℝ)).const_sub (n : ℝ)).const_rpow two_pos).const_sub 1
    simpa [mul_comm] using h
  have hslope : Tendsto (fun s : ℝ => (1 - (2 : ℝ) ^ ((n : ℝ) - n * s)) / (s - 1)) (𝓝[>] 1)
      (𝓝 ((n : ℝ) * Real.log 2)) := by
    refine (hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)).congr fun s => ?_
    simp [slope_def_field]
  have hne : (n : ℝ) * Real.log 2 ≠ 0 :=
    (mul_pos (by exact_mod_cast hn0) (Real.log_pos one_lt_two)).ne'
  refine ⟨_, (hA.div hslope hne).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
  have hs0 : s - 1 ≠ 0 := by linarith [hs.1]
  have hden : 1 - (2 : ℝ) ^ ((n : ℝ) - n * s) ≠ 0 := (sub_pos.2
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (by have := lt_mul_of_one_lt_right (show (0 : ℝ) < n by exact_mod_cast hn0) hs.1; linarith))).ne'
  show (∫ x in dyadicShell, F s x ∂μ) / _ = _
  rw [← IsHomogeneousFamily.mul_integral_eq_setIntegral μ hn hn0 hF hs]
  rw [div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ hden, mul_comm]

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {F : ℝ → V → ℝ}

theorem summable_norm_add_rpow_lattice (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (x₀ : V)
    (hn : finrank ℝ V = n) {r : ℝ} (hr : r < -(n : ℝ)) :
    Summable fun a : Λ => ‖x₀ + (a : V)‖ ^ r := by
  have h := ZLattice.summable_norm_sub_rpow Λ r (by rw [ZLattice.rank ℝ Λ, hn]; exact hr) (-x₀)
  refine h.congr fun a => ?_
  rw [sub_neg_eq_add, add_comm]

theorem finite_lattice_norm_add_lt (Λ : Submodule ℤ V) [DiscreteTopology Λ] (x₀ : V) (R : ℝ) :
    {a : Λ | ¬ R ≤ ‖x₀ + (a : V)‖}.Finite := by
  have hc : IsClosed (Λ.toAddSubgroup : Set V) := AddSubgroup.isClosed_of_discrete
  refine (Set.Finite.preimage Subtype.val_injective.injOn
    (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x := -x₀) (r := R)) hc)).subset fun a ha => ?_
  refine ⟨?_, a.2⟩
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
  exact (not_le.1 ha).le

theorem IsHomogeneousFamily.summable_lattice (hn : finrank ℝ V = n) (hn0 : 0 < n) (hF : IsHomogeneousFamily n F)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (x₀ : V) {s : ℝ}
    (hs : s ∈ Set.Ioo (1 : ℝ) 2) : Summable fun a : Λ => F s (x₀ + a) := by
  obtain ⟨M, _, hM⟩ := IsHomogeneousFamily.exists_abs_le_rpow hF
  have hr : -((n : ℝ) * s) < -(n : ℝ) :=
    neg_lt_neg (lt_mul_of_one_lt_right (by exact_mod_cast hn0) hs.1)
  refine Summable.of_norm_bounded_eventually ((summable_norm_add_rpow_lattice Λ x₀ hn hr).mul_left M) ?_
  filter_upwards [(finite_lattice_norm_add_lt Λ x₀ 1).compl_mem_cofinite] with a ha
  rw [Real.norm_eq_abs]
  exact hM s ⟨hs.1.le, hs.2.le⟩ _ (not_not.1 ha)

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem IsHomogeneousFamily.exists_tendsto_tsum_sub_integral_div (hn : finrank ℝ V = n) (hn0 : 0 < n) (hF : IsHomogeneousFamily n F)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (x₀ : V) :
    ∃ D : ℝ, Tendsto (fun s => (∑' a : Λ, F s (x₀ + a))
      - (∫ x, outsideUnitBall F s x ∂μ) / ZLattice.covolume Λ μ) (𝓝[>] 1) (𝓝 D) := by
  let b := Free.chooseBasis ℤ Λ
  let P := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)
  have : MeasurableVAdd Λ V := (inferInstance : MeasurableVAdd Λ.toAddSubgroup V)
  have : VAddInvariantMeasure Λ V μ := (inferInstance : VAddInvariantMeasure Λ.toAddSubgroup V μ)
  have hP : IsAddFundamentalDomain Λ P μ := ZLattice.isAddFundamentalDomain b μ
  have hPb : Bornology.IsBounded P := ZSpan.fundamentalDomain_isBounded _
  have hPm : MeasurableSet P := ZSpan.fundamentalDomain_measurableSet _
  have hPf : μ P ≠ ⊤ := hPb.measure_lt_top.ne
  have : IsFiniteMeasure (μ.restrict P) := isFiniteMeasure_restrict.2 hPf
  have hcov : ZLattice.covolume Λ μ = μ.real P := ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hP
  have hv : 0 < μ.real P := hcov ▸ ZLattice.covolume_pos Λ μ
  rw [hcov]
  obtain ⟨d, hd⟩ := isBounded_iff_forall_norm_le.1 hPb
  obtain ⟨C, R, hR, hC⟩ := IsHomogeneousFamily.exists_abs_sub_le hF d
  obtain ⟨M, hM0, hM⟩ := IsHomogeneousFamily.exists_abs_outsideUnitBall_le hF
  let T : ℝ → Λ → ℝ := fun s a =>
    F s (x₀ + a) - (∫ p in P, outsideUnitBall F s (x₀ + a + p) ∂μ) / μ.real P
  have hint : ∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ y : V,
      AEStronglyMeasurable (fun p => outsideUnitBall F s (y + p)) (μ.restrict P) := fun s hs y =>
    ((IsHomogeneousFamily.aestronglyMeasurable_outsideUnitBall μ hF hs).comp_measurePreserving (measurePreserving_add_left μ y)).restrict
  have hcont : ∀ a : Λ, ContinuousOn (fun s => T s a) (Set.Icc 1 2) := fun a => by
    refine (hF.2.2 _).sub (ContinuousOn.div_const ?_ _)
    refine continuousOn_of_dominated (bound := fun _ => M) (fun s hs => hint s hs _)
      (fun s hs => ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM s hs _)
      (integrable_const M) (ae_of_all _ fun p => ?_)
    by_cases h : 1 ≤ ‖x₀ + (a : V) + p‖
    · simpa [outsideUnitBall, h] using hF.2.2 (x₀ + (a : V) + p)
    · simpa [outsideUnitBall, h] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc 1 2))
  choose B hB using fun a : Λ =>
    isCompact_Icc.exists_bound_of_continuousOn (hcont a)
  let bd : Λ → ℝ := fun a =>
    if R ≤ ‖x₀ + (a : V)‖ then C * ‖x₀ + (a : V)‖ ^ (-((n : ℝ) + 1)) else B a
  have hbd : Summable bd := by
    refine ((summable_norm_add_rpow_lattice Λ x₀ hn (r := -((n : ℝ) + 1)) (by linarith)).mul_left C).congr_cofinite ?_
    filter_upwards [(finite_lattice_norm_add_lt Λ x₀ R).compl_mem_cofinite] with a ha
    simp only [bd, if_pos (not_not.1 ha)]
  have hT : ∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ a : Λ, ‖T s a‖ ≤ bd a := by
    intro s hs a
    by_cases ha : R ≤ ‖x₀ + (a : V)‖
    · simp only [bd, if_pos ha]
      set y := x₀ + (a : V)
      have hb : ∀ p ∈ P, ‖F s y - outsideUnitBall F s (y + p)‖ ≤ C * ‖y‖ ^ (-((n : ℝ) + 1)) := fun p hp => by
        obtain ⟨h1, h2⟩ := hC s hs y p (hd p hp) ha
        rwa [outsideUnitBall, Set.indicator_of_mem (show y + p ∈ {x : V | 1 ≤ ‖x‖} from h1), Real.norm_eq_abs]
      have hi : IntegrableOn (fun p => outsideUnitBall F s (y + p)) P μ :=
        Integrable.mono' (integrable_const M) (hint s hs y)
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM s hs _)
      have e : T s a = (∫ p in P, (F s y - outsideUnitBall F s (y + p)) ∂μ) / μ.real P := by
        rw [integral_sub (integrable_const _) hi, setIntegral_const, smul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hv.ne']
      rw [e, norm_div, Real.norm_of_nonneg hv.le, div_le_iff₀ hv]
      exact norm_setIntegral_le_of_norm_le_const hPf.lt_top hb
    · simp only [bd, if_neg ha]
      exact hB a s hs
  have hIoo := Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)
  have hlim : Tendsto (fun s => ∑' a : Λ, T s a) (𝓝[>] 1) (𝓝 (∑' a : Λ, T 1 a)) :=
    tendsto_tsum_of_dominated_convergence hbd
      (fun a => ((hcont a 1 (by norm_num)).mono Set.Ioo_subset_Icc_self).tendsto.mono_left
        (nhdsWithin_Ioo_eq_nhdsGT (show (1 : ℝ) < 2 by norm_num)).ge)
      (by filter_upwards [hIoo] with s hs using hT s ⟨hs.1.le, hs.2.le⟩)
  refine ⟨_, hlim.congr' ?_⟩
  filter_upwards [hIoo] with s hs
  have hG := IsHomogeneousFamily.integrable_outsideUnitBall μ hn hn0 hF hs
  have hsF := IsHomogeneousFamily.summable_lattice hn hn0 hF Λ x₀ hs
  have hsT : Summable (T s) := Summable.of_norm_bounded hbd (hT s ⟨hs.1.le, hs.2.le⟩)
  have hsI : Summable fun a : Λ => (∫ p in P, outsideUnitBall F s (x₀ + a + p) ∂μ) / μ.real P :=
    (hsF.sub hsT).congr fun a => sub_sub_cancel _ _
  have htot : ∫ x, outsideUnitBall F s x ∂μ = ∑' a : Λ, ∫ p in P, outsideUnitBall F s (x₀ + a + p) ∂μ := by
    rw [← integral_add_left_eq_self (outsideUnitBall F s) x₀, hP.integral_eq_tsum'' _ (hG.comp_add_left x₀)]
    simp only [Submodule.vadd_def, vadd_eq_add, add_assoc]
  rw [Summable.tsum_sub hsF hsI, tsum_div_const, htot]

theorem exists_tendsto_tsum_sub_div_covolume {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (hn : 0 < Module.finrank ℝ V) (F : ℝ → V → ℝ)
    (hF : IsHomogeneousFamily (Module.finrank ℝ V) F) :
    ∃ I : ℝ → ℝ, (∃ κ : ℝ, Tendsto (fun s => (s - 1) * I s) (𝓝[>] 1) (𝓝 κ)) ∧
      ∀ (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (x₀ : V),
        (∀ s ∈ Set.Ioo (1 : ℝ) 2, Summable fun a : Λ => F s (x₀ + a)) ∧
        ∃ D : ℝ, Tendsto (fun s => (∑' a : Λ, F s (x₀ + a)) - I s / ZLattice.covolume Λ μ) (𝓝[>] 1) (𝓝 D) :=
  ⟨fun s => ∫ x, outsideUnitBall F s x ∂μ, IsHomogeneousFamily.exists_tendsto_sub_one_mul_integral μ rfl hn hF,
    fun Λ _ _ x₀ => ⟨fun _ hs => IsHomogeneousFamily.summable_lattice rfl hn hF Λ x₀ hs,
      IsHomogeneousFamily.exists_tendsto_tsum_sub_integral_div μ rfl hn hF Λ x₀⟩⟩

theorem exists_tendsto_mul_rpow_sub_one (I₀ : ℝ → ℝ) (κ : ℝ) (h : Tendsto (fun s => (s - 1) * I₀ s) (𝓝[>] 1) (𝓝 κ))
    (b : ℝ) (hb : 0 < b) : ∃ l, Tendsto (fun s => I₀ s * (b ^ (s - 1) - 1)) (𝓝[>] 1) (𝓝 l) := by
  have hd : HasDerivAt (fun s : ℝ => b ^ (s - 1)) (Real.log b * 1 * b ^ ((1 : ℝ) - 1)) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_rpow hb
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono _ fun x (hx : x ∈ Set.Ioi (1 : ℝ)) => ne_of_gt hx)
  refine ⟨_, (h.mul hs).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs1
  have : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_gt hs1)
  rw [slope_def_field, sub_self, Real.rpow_zero]
  field_simp

end AnalyticNumberTheory
