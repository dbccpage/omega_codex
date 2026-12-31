import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Growth
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence PowerSeries
variable {p : ℕ} [Fact p.Prime] {f g : PowerSeries ℂ_[p]} {R M N ρ : ℝ} {z : ℂ_[p]}

theorem mp_norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] p := by simp
  rw [this, norm_algebraMap', Padic.norm_p]
theorem mp_term (H : Bd R M f) {r : ℝ} (h0 : 0 ≤ r) (hz : r < R) (k : ℕ) : ‖coeff k f‖ * r ^ k ≤ M * (r / R) ^ k := by
  have R0 : 0 < R := h0.trans_lt hz
  calc ‖coeff k f‖ * r ^ k = (‖coeff k f‖ * R ^ k) * (r / R) ^ k := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (H k) (by positivity)
theorem mp_summable_norm (H : Bd R M f) (hz : ‖z‖ < R) : Summable fun k => ‖coeff k f * z ^ k‖ := by
  have R0 : 0 < R := (norm_nonneg _).trans_lt hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (r := ‖z‖ / R) (by positivity) ((div_lt_one R0).2 hz)).mul_left M)
  rw [norm_mul, norm_pow]; exact mp_term H (norm_nonneg _) hz k
theorem mp_summable (H : Bd R M f) (hz : ‖z‖ < R) : Summable fun k => coeff k f * z ^ k := (mp_summable_norm H hz).of_norm
theorem mp_le (H : Bd R M f) (hz : ‖z‖ ≤ R) : ‖sv f z‖ ≤ M :=
  IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by
    rw [norm_mul, norm_pow]; exact series_bounded_mono H (norm_nonneg _) hz le_rfl k
theorem mp_add (H : Bd R M f) (G : Bd R N g) (hz : ‖z‖ < R) : sv (f + g) z = sv f z + sv g z := by
  simp only [sv, map_add, add_mul]
  exact (mp_summable H hz).tsum_add (mp_summable G hz)
theorem mp_mul (H : Bd R M f) (G : Bd R N g) (hz : ‖z‖ < R) : sv (f * g) z = sv f z * sv g z := by
  rw [sv, sv, sv, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (mp_summable_norm H hz) (mp_summable_norm G hz)]
  refine tsum_congr fun k => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]; ring
theorem mp_smul (c : ℂ_[p]) (f : PowerSeries ℂ_[p]) (z : ℂ_[p]) : sv (c • f) z = c * sv f z := by
  simp only [sv, coeff_smul, smul_eq_mul, mul_assoc, tsum_mul_left]
theorem mp_neg (f : PowerSeries ℂ_[p]) (z : ℂ_[p]) : sv (-f) z = -sv f z := by
  simpa using mp_smul (-1) f z
theorem mp_zero (z : ℂ_[p]) : sv 0 z = 0 := by simp [sv]
theorem mp_X_pow (e : ℕ) (z : ℂ_[p]) : sv (X ^ e) z = z ^ e := by
  rw [sv, tsum_eq_single e] <;> simp +contextual [coeff_X_pow]
theorem mp_X (z : ℂ_[p]) : sv X z = z := by simpa using mp_X_pow 1 z
theorem mp_one (z : ℂ_[p]) : sv 1 z = 1 := by simpa using mp_X_pow 0 z
theorem mp_C (c z : ℂ_[p]) : sv (C c) z = c := by
  have := mp_smul c 1 z
  rwa [mp_one, mul_one, smul_eq_C_mul, mul_one] at this
theorem mp_at_zero (f : PowerSeries ℂ_[p]) : sv f 0 = coeff 0 f := by
  rw [sv, tsum_eq_single 0] <;> simp +contextual
theorem mp_rescale (c : ℂ_[p]) (f : PowerSeries ℂ_[p]) (z : ℂ_[p]) : sv (rescale c f) z = sv f (c * z) :=
  tsum_congr fun k => by rw [coeff_rescale, mul_pow]; ring
theorem mp_ex (u z : ℂ_[p]) : sv (ex u) z = NormedSpace.exp (z * u) := by
  rw [NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun k => by rw [coeff_expSeries₂, mul_pow]; ring
theorem mp_max (H : Bd R M f) {r : ℂ_[p]} (hr : ‖r‖ < R) (h : ∀ z, ‖z‖ ≤ ‖r‖ → ‖sv f z‖ ≤ N) : Bd ‖r‖ N f := fun i => by
  have h0 := h 0 (by simp)
  rw [mp_at_zero] at h0
  have N0 : 0 ≤ N := (norm_nonneg _).trans h0
  by_cases r0 : r = 0
  · subst r0
    cases i with
    | zero => simpa using h0
    | succ i => simpa using N0
  refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
  have R0 : 0 < R := (norm_nonneg _).trans_lt hr
  have h1 : Tendsto (fun k : ℕ => M * (‖r‖ / R) ^ k) atTop (nhds (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one R0).2 hr)).const_mul M
  rw [mul_zero] at h1
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((h1.eventually (gt_mem_nhds (N0.trans_lt hx))).and (eventually_gt_atTop i))
  obtain ⟨z, z1, z2⟩ := exists_generic_point_on_circle (trunc K f).roots.finite_toSet 0 r0
  rw [sub_zero] at z1
  have h2 := gauss_norm_coeff_mul_pow_le_norm_eval_of_generic (trunc K f) z (fun a ha => by rw [z2 a ha, z1]; exact le_max_left _ _) i
  rw [coeff_trunc, if_pos (hK K le_rfl).2, z1] at h2
  have h3 := (mp_summable H (z1.trans_lt hr)).sum_add_tsum_nat_add K
  have h4 : (trunc K f).eval z = sv f z + -∑' k, coeff (k + K) f * z ^ (k + K) := by
    rw [sv, ← h3, ← Polynomial.eval₂_id, eval₂_trunc_eq_sum_range]; simp
  rw [h4] at h2
  refine h2.trans ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h z z1.le).trans hx.le) ?_))
  rw [norm_neg]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
  rw [norm_mul, norm_pow, z1]
  exact (mp_term H (norm_nonneg _) hr _).trans (hK _ (by omega)).1.le

theorem mp_holds : PowerSeriesValueBounds := fun p _ _ _ _ _ H => ⟨fun _ _ => mp_max H, fun z hz => ⟨mp_le H hz.le, fun _ _ G => ⟨mp_add H G hz, mp_mul H G hz⟩,
  fun u hu => ⟨series_bounded_expSeries Fact.out (mp_norm_p (p := p)) ((norm_nonneg _).trans hz.le) hu, mp_ex u z⟩⟩⟩
theorem lp_MP : W0 → PowerSeriesValueBounds := fun _ => mp_holds

theorem mp_ident {ε : ℝ} (H : Bd R M f) (G : Bd R N g) (R0 : 0 < R) (e0 : 0 < ε) (h : ∀ z, ‖z‖ < ε → sv f z = sv g z) : f = g := by
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min R0 e0)
  have B : Bd R (max M N) (f + -g) := series_bounded_add R0.le (series_bounded_mono H R0.le le_rfl (le_max_left _ _))
    (series_bounded_neg (series_bounded_mono G R0.le le_rfl (le_max_right _ _)))
  have := mp_max (N := 0) B (r1.trans_le (min_le_left _ _)) fun z hz => by
    rw [mp_add H (series_bounded_neg G) (hz.trans_lt (r1.trans_le (min_le_left _ _))), mp_neg, h z (hz.trans_lt (r1.trans_le (min_le_right _ _)))]
    simp
  ext k
  have h1 := this k
  have h2 : ‖coeff k (f + -g)‖ ≤ 0 := by
    by_contra c
    exact absurd h1 (not_le.2 (mul_pos (not_le.1 c) (pow_pos r0 k)))
  rw [norm_le_zero_iff, map_add, map_neg, add_neg_eq_zero] at h2
  exact h2

def MpB (ρ : ℝ) (f : PowerSeries ℂ_[p]) : Prop := ∃ R > ρ, ∃ M, Bd R M f
theorem overconvergent_of_bound (H : Bd R M f) (h : ρ < R) : MpB ρ f := ⟨R, h, M, H⟩
theorem boundedBeyondRadius_mono {σ : ℝ} (H : MpB ρ f) (h : σ ≤ ρ) : MpB σ f := by
  obtain ⟨R, h1, H⟩ := H; exact ⟨R, h.trans_lt h1, H⟩
theorem overconvergent_common_bound (h0 : 0 ≤ ρ) (H : MpB ρ f) (G : MpB ρ g) : ∃ R > ρ, ∃ M, Bd R M f ∧ Bd R M g := by
  obtain ⟨R, h1, M, H⟩ := H
  obtain ⟨S, h2, N, G⟩ := G
  have := lt_min h1 h2
  exact ⟨min R S, this, max M N, series_bounded_mono H (h0.trans this.le) (min_le_left _ _) (le_max_left _ _),
    series_bounded_mono G (h0.trans this.le) (min_le_right _ _) (le_max_right _ _)⟩
theorem boundedBeyondRadius_add (h0 : 0 ≤ ρ) (H : MpB ρ f) (G : MpB ρ g) : MpB ρ (f + g) := by
  obtain ⟨R, h, M, H, G⟩ := overconvergent_common_bound h0 H G
  exact ⟨R, h, M, series_bounded_add (h0.trans h.le) H G⟩
theorem boundedBeyondRadius_mul (h0 : 0 ≤ ρ) (H : MpB ρ f) (G : MpB ρ g) : MpB ρ (f * g) := by
  obtain ⟨R, h, M, H, G⟩ := overconvergent_common_bound h0 H G
  exact ⟨R, h, _, series_bounded_mul (h0.trans h.le) H G⟩
theorem boundedBeyondRadius_smul (c : ℂ_[p]) (H : MpB ρ f) : MpB ρ (c • f) := by
  obtain ⟨R, h, M, H⟩ := H; exact ⟨R, h, _, series_bounded_smul c H⟩
theorem boundedBeyondRadius_neg (H : MpB ρ f) : MpB ρ (-f) := by
  obtain ⟨R, h, M, H⟩ := H; exact ⟨R, h, _, series_bounded_neg H⟩
theorem boundedBeyondRadius_sub (h0 : 0 ≤ ρ) (H : MpB ρ f) (G : MpB ρ g) : MpB ρ (f - g) := by
  rw [sub_eq_add_neg]; exact boundedBeyondRadius_add h0 H (boundedBeyondRadius_neg G)
theorem boundedBeyondRadius_zero : MpB ρ (0 : PowerSeries ℂ_[p]) := ⟨ρ + 1, by linarith, 0, series_bounded_zero le_rfl⟩
theorem overconvergent_one : MpB ρ (1 : PowerSeries ℂ_[p]) := ⟨ρ + 1, by linarith, 1, series_bounded_one⟩
theorem overconvergent_C (c : ℂ_[p]) : MpB ρ (C c) := by simpa [smul_eq_C_mul] using boundedBeyondRadius_smul c (overconvergent_one (ρ := ρ))
theorem overconvergent_X (h0 : 0 ≤ ρ) : MpB ρ (X : PowerSeries ℂ_[p]) := ⟨ρ + 1, by linarith, ρ + 1, fun k => by
  rw [coeff_X]; split_ifs with h
  · simp [h]
  · simp; linarith⟩
theorem boundedBeyondRadius_sum {ι : Type*} (h0 : 0 ≤ ρ) (s : Finset ι) {F : ι → PowerSeries ℂ_[p]} (H : ∀ i ∈ s, MpB ρ (F i)) : MpB ρ (∑ i ∈ s, F i) :=
  Finset.sum_induction F (MpB ρ) (fun _ _ => boundedBeyondRadius_add h0) boundedBeyondRadius_zero H
theorem boundedBeyondRadius_prod {ι : Type*} (h0 : 0 ≤ ρ) (s : Finset ι) {F : ι → PowerSeries ℂ_[p]} (H : ∀ i ∈ s, MpB ρ (F i)) : MpB ρ (∏ i ∈ s, F i) :=
  Finset.prod_induction F (MpB ρ) (fun _ _ => boundedBeyondRadius_mul h0) overconvergent_one H
theorem boundedBeyondRadius_pow (h0 : 0 ≤ ρ) (H : MpB ρ f) (k : ℕ) : MpB ρ (f ^ k) := by
  simpa using boundedBeyondRadius_prod h0 (Finset.range k) (F := fun _ => f) fun _ _ => H
theorem boundedBeyondRadius_expSeries {u : ℂ_[p]} (h0 : 0 ≤ ρ) (h : ρ < R) (hu : ‖u‖ * R * p ≤ 1) : MpB ρ (ex u) :=
  overconvergent_of_bound (series_bounded_expSeries Fact.out mp_norm_p (h0.trans h.le) hu) h
theorem seriesValue_add (hz : ‖z‖ ≤ ρ) (H : MpB ρ f) (G : MpB ρ g) : sv (f + g) z = sv f z + sv g z := by
  obtain ⟨R, h, M, H, G⟩ := overconvergent_common_bound ((norm_nonneg _).trans hz) H G
  exact mp_add H G (hz.trans_lt h)
theorem seriesValue_sub (hz : ‖z‖ ≤ ρ) (H : MpB ρ f) (G : MpB ρ g) : sv (f - g) z = sv f z - sv g z := by
  rw [sub_eq_add_neg, seriesValue_add hz H (boundedBeyondRadius_neg G), mp_neg, sub_eq_add_neg]
theorem seriesValue_mul₂ (hz : ‖z‖ ≤ ρ) (H : MpB ρ f) (G : MpB ρ g) : sv (f * g) z = sv f z * sv g z := by
  obtain ⟨R, h, M, H, G⟩ := overconvergent_common_bound ((norm_nonneg _).trans hz) H G
  exact mp_mul H G (hz.trans_lt h)
theorem seriesValue_sum {ι : Type*} (hz : ‖z‖ ≤ ρ) (s : Finset ι) {F : ι → PowerSeries ℂ_[p]} (H : ∀ i ∈ s, MpB ρ (F i)) :
    sv (∑ i ∈ s, F i) z = ∑ i ∈ s, sv (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mp_zero]
  | insert a s ha ih =>
    have k := fun i hi => H i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, seriesValue_add hz (H a (by simp)) (boundedBeyondRadius_sum ((norm_nonneg _).trans hz) s k), ih k]
theorem seriesValue_prod {ι : Type*} (hz : ‖z‖ ≤ ρ) (s : Finset ι) {F : ι → PowerSeries ℂ_[p]} (H : ∀ i ∈ s, MpB ρ (F i)) :
    sv (∏ i ∈ s, F i) z = ∏ i ∈ s, sv (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mp_one]
  | insert a s ha ih =>
    have k := fun i hi => H i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, seriesValue_mul₂ hz (H a (by simp)) (boundedBeyondRadius_prod ((norm_nonneg _).trans hz) s k), ih k]
theorem seriesValue_pow (hz : ‖z‖ ≤ ρ) (H : MpB ρ f) (k : ℕ) : sv (f ^ k) z = sv f z ^ k := by
  simpa using seriesValue_prod hz (Finset.range k) (F := fun _ => f) fun _ _ => H
theorem powerSeries_eq_of_seriesValue_eq_near_zero {ε : ℝ} (H : MpB 0 f) (G : MpB 0 g) (e0 : 0 < ε) (h : ∀ z, ‖z‖ < ε → sv f z = sv g z) : f = g := by
  obtain ⟨R, R0, M, H, G⟩ := overconvergent_common_bound le_rfl H G
  exact mp_ident H G R0 e0 h
end ProPGrothendieck.PadicSimpsonCocycles
