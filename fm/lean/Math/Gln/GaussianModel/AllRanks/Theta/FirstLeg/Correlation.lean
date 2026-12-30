import Gln.GaussianModel.AllRanks.Theta.FirstLeg.Norm
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff
noncomputable section
namespace Grand.Theta
open Filter Topology MeasureTheory 𝔸 Scalar Test ComplexConjugate
variable {n N : ℕ} {ε : ℝ}

theorem compact_box (R N) : IsCompact (Scalar.box n R N) := by
  convert ((isCompact_closedBall (0 : Euc (Fin n)) R).prod (isCompact_lattice (q := (N : ℚ)⁻¹))).image (f := fun p => vec p.1 p.2) (by fun_prop)
  exact Set.ext fun x => ⟨fun h => ⟨(real x, finite x), ⟨by simpa using h.1, h.2⟩, rfl⟩, fun ⟨p, h, e⟩ => e ▸ ⟨by simpa using h.1, h.2⟩⟩

theorem support_cutoff {R} {φ : Test (Fin n) ℂ} (l : φ.level ∣ N) (z : N ≠ 0) (p : 0 < R) : Function.support (cutoff R φ) ⊆ Scalar.box n R N :=
  fun x h => ⟨of_cutoff p h, lives ((level_cutoff_dvd R φ).trans l) z x h⟩

theorem eventually_far_le (φ : Test (Fin n) ℂ) (p : 0 < ε) : ∀ᶠ x in cocompact _, ‖φ x‖ ≤ ε := by
  obtain ⟨R, h, q⟩ := (((tendsto_cutoff φ 0 0).eventually_le_const p).and (eventually_gt_atTop 0)).exists
  filter_upwards [(compact_box R φ.level).compl_mem_cocompact] with x m
  grw [← h, ← norm_le_seminorm _ 0 x]
  simp [Function.support_subset_iff'.1 (support_cutoff dvd_rfl φ.level_ne_zero q) x m]

theorem tendsto_embed_cutoff (φ : Test (Fin n) ℂ) (m : ℕ) : Tendsto (fun R : ℝ => R ^ m * ‖embed (φ - cutoff R φ)‖) atTop (𝓝 0) := by
  obtain ⟨k, C, p, h⟩ := seminorm_transform_le (Fin n) ℂ (n + 1)
  have lim := (tendsto_cutoff φ m (n + 1)).max ((tendsto_cutoff φ m k).const_mul (C * φ.level ^ n))
  rw [mul_zero, max_self] at lim
  refine squeeze_zero' ?_ ?_ lim <;> filter_upwards [eventually_ge_atTop 0] with R r
  · positivity
  rw [mul_left_comm _ (R ^ m), ← mul_max_of_nonneg _ _ (by positivity)]
  have l := Nat.le_of_dvd φ.level_pos (level_sub_dvd dvd_rfl (level_cutoff_dvd R φ))
  have := (φ - cutoff R φ).seminorm_nonneg k
  exact mul_le_mul_of_nonneg_left (norm_embed_le_iff.2 fun x => have := weight_pos x; ⟨by grw [norm_le_decay, decay_le_seminorm, ← le_max_left],
    by grw [norm_le_decay, decay_le_seminorm, h, l, ← le_max_right, Fintype.card_fin, ← mul_assoc]⟩) (by positivity)

theorem exists_integral_le (n N) : ∃ C > 0, ∀ (f : (Fin n → 𝔸) → ℝ) c, Lives N f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ c * weight x) → ∫ x, f x ≤ C * c := by
  have i : Integrable fun x : Fin n → 𝔸 => (lattice (Fin n) (N : ℚ)⁻¹ : Set _).indicator 1 (finite x) * weight x :=
    integrable_parts (𝕜 := ℝ) (f := fun u : Euc (Fin n) => (1 + ‖u‖) ^ (-(n + 1 / 2 : ℝ)))
      ((integrableOn_const isCompact_lattice.measure_ne_top).integrable_indicator isCompact_lattice.measurableSet) (integrable_one_add_norm (by simp))
  refine ⟨max (∫ x : Fin n → 𝔸, (lattice (Fin n) (N : ℚ)⁻¹ : Set _).indicator 1 (finite x) * weight x) 1, by positivity, fun f c l p le =>
    (integral_mono_of_nonneg (.of_forall p) (i.mul_const c) (.of_forall fun x => ?_)).trans ?_⟩
  · by_cases m : finite x ∈ lattice (Fin n) (N : ℚ)⁻¹
    exacts [by simpa [m, mul_comm] using le x, by simp [m, not_not.1 (mt (l x) m)]]
  · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (le_max_left ..) (nonneg_of_mul_nonneg_left ((p 0).trans (le 0)) (weight_pos 0))

def corr (κ ν : Test (Fin n) ℂ) : Banach n := ∫ y, conj (ν y) • embed (Test.translate (-y) κ)

def moment (ν : Test (Fin n) ℂ) : ℝ := ∫ y, ‖ν y‖ * (1 + ‖real y‖) ^ (n + 1)

variable (κ κ' ν : Test (Fin n) ℂ)

theorem integrable_moment : Integrable fun y => ‖ν y‖ * (1 + ‖real y‖) ^ (n + 1) :=
  ((integrable_envelope (k := n + 1) ν.level (by simp)).const_mul (ν.seminorm (n + 1 + (n + 1)))).mono' (Continuous.aestronglyMeasurable (by fun_prop)) <|
    .of_forall fun y => by
      grw [Real.norm_of_nonneg (by positivity), ν.hasLevel.le_envelope (n + 1 + (n + 1)), envelope, envelope, pow_add _ (n + 1)]
      exact le_of_eq (by field_simp)

theorem norm_term_le (y) : ‖ν y‖ * ‖embed (Test.translate (-y) κ)‖ ≤ ‖ν y‖ * (1 + ‖real y‖) ^ (n + 1) * ‖embed κ‖ := by
  grw [norm_embed_translate, map_neg, norm_neg, mul_assoc]

theorem integrable_conj_smul_translate : Integrable fun y => conj (ν y) • embed (Test.translate (-y) κ) :=
  ((integrable_moment ν).mul_const ‖embed κ‖).mono' ((Complex.continuous_conj.comp ν.continuous).smul (continuous_embed κ)).aestronglyMeasurable <|
    .of_forall fun y => by simpa [norm_smul] using norm_term_le κ ν y

theorem norm_correlation_sub_le_moment_mul : ‖corr κ ν - corr κ' ν‖ ≤ moment ν * ‖embed (κ - κ')‖ := by
  rw [corr, corr, ← integral_sub (integrable_conj_smul_translate ..) (integrable_conj_smul_translate ..), moment, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((integrable_moment ν).mul_const _) (.of_forall fun y => by simpa [← smul_sub, norm_smul] using norm_term_le (κ - κ') ν y)

theorem translateCorrelation_fst (x) : (corr κ ν).1 x = (∫ ξ, psi (x ⬝ᵥ ξ) * (transform κ ξ * conj (transform ν ξ))) / weight x := by
  refine (((BoundedContinuousFunction.evalCLM ℂ x).comp (.fst ℂ ..)).integral_comp_comm (integrable_conj_smul_translate κ ν)).symm.trans ?_
  have := parseval (Test.translate (-x) κ) ν
  simp only [transform_translate, neg_neg, modulate_apply, smul_eq_mul, mul_assoc] at this
  rw [this, ← integral_div]; exact congrArg _ (funext fun y => by simp [embed_fst]; ring_nf)

theorem translateCorrelation_snd (x) : (corr κ ν).2 x = transform κ x * conj (transform ν x) / weight x := by
  refine (((BoundedContinuousFunction.evalCLM ℂ x).comp (.snd ℂ ..)).integral_comp_comm (integrable_conj_smul_translate κ ν)).symm.trans ?_
  rw [transform_apply ν, ← integral_conj, ← integral_const_mul, ← integral_div]
  exact congrArg _ (funext fun y => by simp [embed_snd, transform_translate, conj_psi, dotProduct_comm x]; ring)

structure IsPair (K : Set (Banach n)) (φ κ ν : Test (Fin n) ℂ) (ε : ℝ) : Prop where
  pos : 0 < ∫ x, ‖ν x‖
  mean : ‖corr κ ν - embed φ‖ ≤ ε
  near : ∃ d : (Fin n → 𝔸) → ℝ, Continuous d ∧ ∫ u, ‖ν u‖ * d u ≤ ε * ∫ x, ‖ν x‖ ∧
    ∀ u (c : ℂ), ‖c‖ ≤ 2 * ∫ x, ‖ν x‖ → ∃ Y ∈ K, ‖c • embed (Test.translate (-u) κ) - Y‖ ≤ d u

variable {κ ν} in
theorem eventually_isPair {φ} (ne : ν ≠ 0) (h : ‖corr κ ν - embed φ‖ < ε) :
    ∃ K, IsCompact K ∧ ∃ w > 0, ∀ᶠ R' in atTop, w ≤ ∫ x, ‖cutoff R' ν x‖ ∧ ∀ᶠ R in atTop, IsPair K φ (cutoff R κ) (cutoff R' ν) ε := by
  have p := (norm_nonneg _).trans_lt h
  have cX := continuous_embed κ
  have i : Integrable fun u => ‖ν u‖ * ‖embed (Test.translate (-u) κ)‖ := by simpa [norm_smul] using (integrable_conj_smul_translate κ ν).norm
  obtain ⟨Y, cY, sY, iY, small⟩ : ∃ Y, Continuous Y ∧ HasCompactSupport Y ∧ Integrable (fun u => ‖ν u‖ * ‖embed (Test.translate (-u) κ) - Y u‖) ∧
      ∫ u, ‖ν u‖ * ‖embed (Test.translate (-u) κ) - Y u‖ ≤ ε / 4 := by
    let E := CompactExhaustion.choice (Fin n → 𝔸)
    choose χ one _ s b using fun k => exists_continuous_one_zero_of_isCompact (E.isCompact k) isClosed_empty (by simp)
    let F (k u) := ‖ν u‖ * ‖embed (Test.translate (-u) κ) - χ k u • embed (Test.translate (-u) κ)‖
    have m (k) : AEStronglyMeasurable (F k) := (ν.continuous.norm.mul (cX.sub ((χ k).continuous.smul cX)).norm).aestronglyMeasurable
    have le (k) : ∀ᵐ u, ‖F k u‖ ≤ ‖ν u‖ * ‖embed (Test.translate (-u) κ)‖ := .of_forall fun u => (Real.norm_of_nonneg (by positivity)).trans_le <|
      mul_le_mul_of_nonneg_left (by
        nth_rw 1 [← one_smul ℝ (embed _)]
        rw [← sub_smul, norm_smul_of_nonneg (sub_nonneg.2 (b k u).2)]; exact mul_le_of_le_one_left (by simp) (by simpa using (b k u).1)) (by simp)
    obtain ⟨k, h⟩ := ((tendsto_integral_of_dominated_convergence (f := 0) _ m i le <| .of_forall fun u =>
      tendsto_atTop_of_eventually_const (i₀ := E.find u) fun k l => by simp [F, one k (E.mem_iff_find_le.2 l)]).eventually_le_const (u := ε / 4) (by simpa)).exists
    exact ⟨_, (χ k).continuous.smul cX, (s k).smul_right, i.mono' (m k) (le k), h⟩
  refine ⟨_, (isCompact_closedBall (0 : ℂ) (2 * ∫ x, ‖ν x‖)).smul_set (sY.isCompact_range cY), ?_⟩
  have lim (u) : Tendsto (cutoff · ν u) atTop (𝓝 (ν u)) :=
    tendsto_nhds_of_eventually_eq (((eventually_gt_atTop 0).and (eventually_ge_atTop _)).mono fun R h => cutoff_eq ν h.1 h.2)
  have l₁ := tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun R => (cutoff R ν).integrable.norm.1) (by simp [norm_cutoff_le]) ν.integrable.norm
    (.of_forall fun u => (lim u).norm)
  have l₂ : Tendsto (fun R => corr κ (cutoff R ν)) atTop (𝓝 (corr κ ν)) := tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun R => (integrable_conj_smul_translate ..).1) (.of_forall fun R => .of_forall fun u => by grw [norm_smul, Complex.norm_conj, norm_cutoff_le]) i
    (.of_forall fun u => ((Complex.continuous_conj.tendsto _).comp (lim u)).smul_const _)
  obtain ⟨x, ne⟩ := DFunLike.ne_iff.1 ne
  obtain ⟨w, w0, lt⟩ := exists_between (integral_pos_of_integrable_nonneg_nonzero ν.continuous.norm ν.integrable.norm (fun _ => norm_nonneg _) (norm_ne_zero_iff.2 ne))
  refine ⟨w, w0, ((l₁.eventually_const_le lt).and ((l₂.sub_const (embed φ)).norm.eventually_lt_const h)).mono fun R' ⟨wide, lt⟩ => ⟨wide, ?_⟩⟩
  have pos := w0.trans_le wide
  have l₃ (c : ℝ) : Tendsto (fun R => c * ‖embed (κ - cutoff R κ)‖) atTop (𝓝 0) := by simpa using (tendsto_embed_cutoff κ 0).const_mul c
  filter_upwards [(l₃ (moment (cutoff R' ν))).eventually_le_const (sub_pos.2 lt), (l₃ (moment ν)).eventually_le_const (div_pos p four_pos)] with R a b
  refine ⟨pos, ?_, fun u => (2 * ∫ x, ‖cutoff R' ν x‖) * ‖embed (Test.translate (-u) (cutoff R κ)) - Y u‖, ((continuous_embed _).sub cY).norm.const_mul _, ?_,
    fun u c l => ⟨_, Set.smul_mem_smul (mem_closedBall_zero_iff.2 (l.trans ?_)) ⟨u, rfl⟩, by grw [← smul_sub, norm_smul, l]⟩⟩
  · grw [norm_sub_le_norm_sub_add_norm_sub _ (corr κ (cutoff R' ν)), norm_sub_rev, norm_correlation_sub_le_moment_mul]; linarith
  · have : ∫ u, ‖cutoff R' ν u‖ * ‖embed (Test.translate (-u) (cutoff R κ)) - Y u‖ ≤ _ := integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      (((integrable_moment ν).mul_const ‖embed (κ - cutoff R κ)‖).add iY) <| .of_forall fun u => by
        dsimp only [Pi.add_apply]
        grw [norm_cutoff_le, ← norm_term_le, map_sub, map_sub, norm_sub_le_norm_sub_add_norm_sub _ (embed (Test.translate (-u) κ)), norm_sub_rev, mul_add]
    rw [integral_add' ((integrable_moment ν).mul_const _) iY, integral_mul_const, ← moment] at this
    simp only [mul_left_comm _ (2 * _ : ℝ), integral_const_mul]
    grw [this, b, small]; linarith
  · grw [integral_mono (cutoff R' ν).integrable.norm ν.integrable.norm (norm_cutoff_le R' ν)]

end Grand.Theta
