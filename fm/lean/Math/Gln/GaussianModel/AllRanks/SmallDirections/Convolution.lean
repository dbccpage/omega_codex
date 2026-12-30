import Gln.GaussianModel.AllRanks.SmallDirections.VanishingApproximation

noncomputable section

namespace Grand

open Finset Filter Topology Scalar Test 𝔸 MeasureTheory
open scoped BoundedContinuousFunction

variable {n N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}

namespace Scalar

theorem sum_words_sq {β : Type} [Fintype β] {p f : β → ℝ} (one : ∑ a, p a = 1) (zero : ∑ a, p a * f a = 0) (l : ℕ) (c : ℝ) :
    ∑ w : Fin l → β, (∏ i, p (w i)) * (c + ∑ i, f (w i)) ^ 2 = c ^ 2 + l * ∑ a, p a * f a ^ 2 := by
  induction l generalizing c with
  | zero => simp
  | succ l h =>
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← mul_sum, ← add_assoc, h]
    simp only [add_sq, mul_add, sum_add_distrib, ← sum_mul, one, mul_left_comm (p _) (2 * c), ← mul_sum, zero]; push_cast; ring

theorem compact_law {Q : Set E} (compact : IsCompact Q) (e : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ {β : Type} [Fintype β] (p : β → ℝ) (x : β → E), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → (∀ a, x a ∈ Q) →
      ∑ w : Fin l → β, (∏ i, p (w i)) * ‖(l : ℝ)⁻¹ • ∑ i, x (w i) - ∑ a, p a • x a‖ ≤ ε := by
  classical
  obtain ⟨t, -, net⟩ := compact.elim_nhds_subcover _ fun x _ => Metric.closedBall_mem_nhds x (div_pos e four_pos)
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt (div_pos e four_pos) (∑ c ∈ t, ‖c‖)
  filter_upwards [eventually_ne_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat η⁻¹).eventually_le_const pos] with l z large β _ p x q one mem
  choose k into near using fun a => show ∃ c ∈ t, ‖x a - c‖ ≤ ε / 4 by simpa [dist_eq_norm] using net (mem a)
  let f (c a) : ℝ := (if k a = c then 1 else 0) - ∑ b with k b = c, p b
  have total : ∑ w : Fin l → β, ∏ i, p (w i) = 1 := by rw [← Fintype.sum_pow, one, one_pow]
  have mass (w : Fin l → β) : 0 ≤ ∏ i, p (w i) := prod_nonneg fun _ _ => q _
  have law (c) : ∑ w : Fin l → β, (∏ i, p (w i)) * |(l : ℝ)⁻¹ * ∑ i, f c (w i)| ≤ 2 * η := by
    have le (y : ℝ) : |y| ≤ η + y ^ 2 / η := by field_simp; nlinarith [sq_abs y, sq_nonneg (|y| - η)]
    have var := sum_words_sq (f := f c) one (by simp [f, mul_sub, ← sum_mul, one, sum_filter]) l 0
    have : ∑ a, p a * f c a ^ 2 ≤ 1 := (sum_le_sum fun a _ => mul_le_of_le_one_right (q a) ((sq_le_one_iff_abs_le_one _).2
      (abs_sub_le_of_nonneg_of_le (by positivity) (by split_ifs <;> simp) (sum_nonneg fun _ _ => q _) ((sum_le_univ_sum_of_nonneg q).trans one.le)))).trans one.le
    grw [sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (le _) (mass w)]
    simp only [zero_add] at var
    simp only [mul_add, sum_add_distrib, ← sum_mul, total, ← mul_div_assoc, ← sum_div, mul_pow, mul_left_comm _ ((l : ℝ)⁻¹ ^ 2), ← mul_sum, var]
    grw [this, two_mul, one_mul]; exact add_le_add le_rfl (le_of_eq_of_le (by field) large)
  have split (w : Fin l → β) : ‖(l : ℝ)⁻¹ • ∑ i, x (w i) - ∑ a, p a • x a‖ ≤ ∑ c ∈ t, |(l : ℝ)⁻¹ * ∑ i, f c (w i)| * ‖c‖ + ε / 2 := by
    have a (a) : ∑ c ∈ t, f c a • c = k a - ∑ b, p b • k b := by simp [f, sub_smul, sum_filter, sum_smul, sum_comm (s := t), into]
    have b : ∑ c ∈ t, ((l : ℝ)⁻¹ * ∑ i, f c (w i)) • c = (l : ℝ)⁻¹ • ∑ i, k (w i) - ∑ b, p b • k b := by
      simp only [mul_smul, ← smul_sum, sum_smul, sum_comm (s := t), a]; simp [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, z]
    rw [show (l : ℝ)⁻¹ • ∑ i, x (w i) - ∑ a, p a • x a = ∑ c ∈ t, ((l : ℝ)⁻¹ * ∑ i, f c (w i)) • c + ((l : ℝ)⁻¹ • ∑ i, (x (w i) - k (w i)) - ∑ a, p a • (x a - k a)) by
      simp only [b, smul_sub, sum_sub_distrib]; abel]
    refine norm_add_le_of_le (norm_sum_le_of_le _ fun _ _ => (norm_smul ..).le) ?_
    grw [norm_sub_le, norm_smul, norm_sum_le_of_le _ fun i _ => near (w i),
      norm_sum_le_of_le (f := fun a => p a • (x a - k a)) (n := (p · * (ε / 4))) _ fun a _ => by grw [norm_smul, near, Real.norm_of_nonneg (q a)]]
    simp [← sum_mul, one, z]; linarith
  grw [sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (split w) (mass w)]
  simp only [mul_add, sum_add_distrib, mul_sum t, ← mul_assoc, sum_comm (t := t), ← sum_mul, total]
  grw [sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (law c) (norm_nonneg c), ← mul_sum]; linarith

def weighted : Test (Fin n) E →ₗ[ℝ] (Fin n → 𝔸) →ᵇ E where
  toFun φ := .ofNormedAddCommGroup (fun x => (weight x)⁻¹ • φ x)
    ((Continuous.inv₀ (.rpow_const (by fun_prop) fun _ => .inl (by positivity)) fun x => (weight_pos x).ne').smul φ.continuous) (decay φ) fun x => by
      simpa [norm_smul, abs_of_pos (weight_pos x), inv_mul_le_iff₀' (weight_pos x)] using norm_le_decay φ x
  map_add' φ ψ := DFunLike.ext _ _ fun x => smul_add (weight x)⁻¹ (φ x) (ψ x)
  map_smul' c φ := DFunLike.ext _ _ fun x => smul_comm (weight x)⁻¹ c (φ x)

theorem norm_weighted (φ : Test (Fin n) E) : ‖weighted φ‖ = decay φ := (weighted φ).norm_eq_iSup_norm.trans <| iSup_congr fun x =>
  (norm_smul (weight x)⁻¹ (φ x)).trans (by simp [abs_of_pos (weight_pos x), inv_mul_eq_div])

def Gauged (T : Test (Fin n) ℝ →ₗ[ℝ] E) : Prop := ∃ k, ∃ C > 0, ∀ φ, ‖T φ‖ ≤ C * φ.gauge k

theorem norm_apply_le (φ : Test (Fin n) E) (x) : ‖φ x‖ ≤ decay φ := (norm_le_decay φ x).trans (mul_le_of_le_one_right (apply_nonneg ..) (weight_le_one x))

theorem Gauged.of_le {T : Test (Fin n) ℝ →ₗ[ℝ] E} (h : ∀ φ, ‖T φ‖ ≤ cheb φ) : Gauged T :=
  have ⟨k, C, p, l⟩ := cheb_le_gauge n; ⟨k, C, p, fun φ => (h φ).trans (l φ)⟩

variable (n) in
theorem exists_embed : ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B) (T : Test (Fin n) ℝ →ₗ[ℝ] B), ∀ φ, ‖T φ‖ = cheb φ :=
  ⟨WithLp 1 (((Fin n → 𝔸) →ᵇ ℝ) × ((Fin n → 𝔸) →ᵇ ℂ)), inferInstance, inferInstance, inferInstance,
    (WithLp.linearEquiv 1 ℝ _).symm.toLinearMap ∘ₗ weighted.prod (weighted ∘ₗ hat), by simp [WithLp.prod_norm_eq_of_L1, norm_weighted, cheb_eq]⟩

theorem Gauged.continuous {T : Test (Fin n) ℝ →ₗ[ℝ] E} (h : Gauged T) (σ) : Continuous fun u => T (Test.translate u σ) :=
  have ⟨k, C, _, h⟩ := h
  continuous_iff_continuousAt.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (by simp) (fun a => map_sub T _ _ ▸ h (Test.translate a σ - Test.translate b σ)) (by simpa using (tendsto_gauge_translate σ b k).const_mul C))

variable {β : (Fin n → 𝔸) → ℝ}

theorem exists_integral (σ : Test (Fin n) ℝ) (c : Continuous β) (s : HasCompactSupport β) : ∃ τ, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : Test (Fin n) ℝ →ₗ[ℝ] E), Gauged T → T τ = ∫ u, β u • T (Test.translate (-u) σ) := by
  obtain ⟨N, h, fin⟩ := (σ.hasLevel.eventually.and (eventually_subset_lattice (s.image continuous_finite))).exists
  obtain ⟨R, inf⟩ := s.exists_bound_of_continuousOn continuous_real.continuousOn
  have level {u} (z : β u ≠ 0) := level_translate_dvd (a := -u) h.dvd (neg_mem (fin _ ⟨u, subset_closure z, rfl⟩))
  have int : Integrable (‖β ·‖) := (c.integrable_of_hasCompactSupport s).norm
  have bound (k) : ∃ C : ℝ, ∀ j u, ‖β u * coeff j (Test.translate (-u) σ)‖ * (modulatedWindow j).gauge k ≤ C * j.weight⁻¹ * ‖β u‖ := by
    obtain ⟨A, p, a⟩ := gauge_wave_le_weight_pow (Fin n) k
    obtain ⟨l, B, q, b⟩ := coeff_le (Fin n) ℝ (k + 1)
    refine ⟨A * (B * (N ^ l * ((1 + R) ^ l * σ.seminorm l))), fun j u => ?_⟩
    obtain z | z := eq_or_ne (β u) 0
    · simp [z]
    have := j.one_le_weight
    have := σ.seminorm_nonneg l
    grw [a, ← inf u (subset_closure z), ← norm_neg (real u), ← map_neg, ← gauge_le (level z) h.ne_zero (seminorm_translate_le ..), ← b _ j, norm_mul]; exact le_of_eq (by field)
  obtain ⟨τ, sums⟩ := exists_sums (φ := fun j => (∫ u, β u * coeff j (Test.translate (-u) σ)) • modulatedWindow j) h.ne_zero (fun j => by
    by_cases! z : ∀ u, β u * coeff j (Test.translate (-u) σ) = 0
    · simp [z]
    obtain ⟨u, z⟩ := z
    exact (level_smul_dvd ..).trans ((fits_of_coeff (right_ne_zero_of_mul z)).level_dvd.trans (level (left_ne_zero_of_mul z)))) fun k => by
      obtain ⟨C, l⟩ := bound k
      refine (((WaveIndex.summable_weight _).mul_left C).mul_right (∫ u, ‖β u‖)).of_nonneg_of_le (fun _ => seminorm_nonneg ..) fun j => ?_
      grw [seminorm_smul, seminorm_le_gauge, ← Real.norm_of_nonneg ((modulatedWindow j).gauge_nonneg k), ← norm_mul, ← integral_mul_const, ← integral_const_mul]
      exact norm_integral_le_of_norm_le (int.const_mul _) (.of_forall fun u => by grw [norm_mul, Real.norm_of_nonneg ((modulatedWindow j).gauge_nonneg k), l])
  refine ⟨τ, fun T ⟨k, A, p, le⟩ => (sums.apply (T := T) (.of_gauge le h.ne_zero)).unique ?_⟩
  obtain ⟨C, l⟩ := bound k
  simp only [map_smul, ← integral_smul_const]
  refine hasSum_integral_of_dominated_convergence (fun j u => A * (C * j.weight⁻¹ * ‖β u‖))
    (fun j => ((c.mul ((Gauged.continuous (T := coeff j) ?_ σ).comp continuous_neg)).smul continuous_const).aestronglyMeasurable)
    (fun j => .of_forall fun u => by grw [norm_smul, le, mul_left_comm, l]) (.of_forall fun _ => (((WaveIndex.summable_weight _).mul_left C).mul_right _).mul_left A)
    (by simpa only [tsum_mul_left, tsum_mul_right] using (int.const_mul _).const_mul A)
    (.of_forall fun u => by simpa only [mul_smul] using (hasSum_modulatedWindow T (.of_gauge le (level_ne_zero _))).const_smul (β u))
  obtain ⟨l, B, q, b⟩ := coeff_le (Fin n) ℝ 0
  exact ⟨l, B, q, fun φ => by simpa using b φ j⟩

variable (n) in
theorem exists_far_bump [NeZero n] (z : N ≠ 0) : ∃ β : Test (Fin n) ℝ, β.level ∣ N ∧ HasCompactSupport β ∧ (∀ x, 0 ≤ β x) ∧ 0 < ∫ x, β x ∧
    (∀ x ∈ tsupport β, 1 ≤ ‖real x‖ ∧ finite x ∈ lattice (Fin n) (N : ℚ)⁻¹) ∧ ∀ ξ, finite ξ ∉ lattice (Fin n) N → hat β ξ = 0 := by
  obtain ⟨u, three⟩ := exists_norm_eq (Euc (Fin n)) zero_le_three
  have q : (N : ℚ)⁻¹ ≠ 0 := by simpa
  obtain ⟨f, c, p, one, supp⟩ := exists_bump_at u _ q
  refine ⟨_, level_cell_inv_dvd f (zero_mem _) dvd_rfl, c, p, (Test.continuous _).integral_pos_of_hasCompactSupport_nonneg_nonzero c p (ne_zero_of_eq_one one.self_of_nhds),
    fun x m => (supp x m).imp_left fun l => by rw [dist_eq_norm'] at l; linarith [norm_sub_norm_le u (real x)], fun ξ h => ?_⟩
  rw [hat_eq, show toComplex (cell f 0 (N : ℚ)⁻¹) = cell (f.postcompCLM Complex.ofRealCLM) 0 (N : ℚ)⁻¹ from
    Test.ext fun x => by simp only [toComplex_apply, cell_apply _ _ q]; split_ifs <;> simp, transform_cell]
  simp [cell_of_notMem, h]

end Scalar

namespace Test

theorem large_numbers (φ : Test (Fin n) ℝ) {Q : Set (Fin n → 𝔸)} (c : IsCompact Q) (e : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ {β : Type} [Fintype β] (p : β → ℝ) (x : β → Fin n → 𝔸), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → (∀ a, x a ∈ Q) →
      ∑ w : Fin l → β, (∏ i, p (w i)) * cheb ((l : ℝ)⁻¹ • ∑ i, translate (x (w i)) φ - ∑ a, p a • translate (x a) φ) ≤ ε :=
  have ⟨_, _, _, _, embed, norm_embed⟩ := exists_embed n
  (compact_law (c.image ((Gauged.of_le (norm_embed · |>.le)).continuous φ)) e).mono fun l h β _ p x q one m => by
    simpa only [← norm_embed, map_sub, map_smul, map_sum] using h p (fun a => embed (translate (x a) φ)) q one fun a => ⟨_, m a, rfl⟩

theorem exists_convolve (σ : Test (Fin n) ℝ) {β : (Fin n → 𝔸) → ℝ} (c : Continuous β) (s : HasCompactSupport β) (p : ∀ u, 0 ≤ β u) :
    ∃ τ : Test (Fin n) ℝ, (∀ x, τ x = ∫ u, σ (u + x) * β u) ∧
      ∀ φ ε, (∀ u, β u ≠ 0 → cheb (translate (-u) σ - φ) ≤ ε) → cheb (τ - (∫ u, β u) • φ) ≤ (∫ u, β u) * ε := by
  obtain ⟨B, _, _, _, embed, norm_embed⟩ := exists_embed n
  have gauged_embed := Gauged.of_le (norm_embed · |>.le)
  obtain ⟨τ, h⟩ := Scalar.exists_integral σ c s
  have int : Integrable β := c.integrable_of_hasCompactSupport s
  refine ⟨τ, fun x => by simpa [add_comm, mul_comm] using h (eval x) (.of_le fun φ => (norm_apply_le φ x).trans (decay_le_cheb φ)), fun φ ε l => ?_⟩
  rw [← norm_embed, map_sub, map_smul, h _ gauged_embed, ← integral_smul_const, ← integral_sub _ (int.smul_const _), ← integral_mul_const]
  · refine norm_integral_le_of_norm_le (int.mul_const ε) (.of_forall fun u => ?_)
    rw [← smul_sub, ← map_sub, norm_smul, norm_embed, Real.norm_of_nonneg (p u)]
    obtain z | z := eq_or_ne (β u) 0
    exacts [by simp [z], mul_le_mul_of_nonneg_left (l u z) (p u)]
  · exact (c.smul ((gauged_embed.continuous σ).comp continuous_neg)).integrable_of_hasCompactSupport s.smul_right

variable [NeZero n]

theorem exists_wide [CompleteSpace E] {embed : Test (Fin n) ℝ →ₗ[ℝ] E} (norm_embed : ∀ φ, ‖embed φ‖ = cheb φ)
    (σ : Test (Fin n) ℝ) (m : ∫ x, σ x = 0) (l : σ.level ∣ N) (z : N ≠ 0) (R : ℝ) (e : 0 < ε) :
    ∃ β : Test (Fin n) ℝ, HasCompactSupport β ∧ (∀ x, 0 ≤ β x) ∧ ∫ x, β x = 1 ∧ (∀ x, β x ≠ 0 → R ≤ ‖real x‖ ∧ finite x ∈ lattice (Fin n) (N : ℚ)⁻¹) ∧
      ‖∫ u, β u • embed (translate (-u) σ)‖ ≤ ε := by
  obtain ⟨γ, level, c, p, mass, supp, dual⟩ := exists_far_bump n z
  obtain ⟨δ, pos : 0 < δ, far, small⟩ := (eventually_mem_nhdsWithin.and (((((continuous_mul_const R).tendsto' 0 0 (zero_mul R)).eventually_le_const one_pos).filter_mono
    nhdsWithin_le_nhds).and (eventually_zoom ((∫ x, γ x)⁻¹ • reflect (hat γ)) (hat σ) (by simp [hat_eq, transform_apply_zero, integral_complex_ofReal, m])
    ((level_transform_dvd _).trans ((level_map_dvd ..).trans l))
    ((level_smul_dvd ..).trans ((level_reflect_dvd _).trans ((level_transform_dvd _).trans ((level_map_dvd ..).trans level)))) z (fun x h => by simp [dual, h]) e))).exists
  set β := (δ ^ n * (∫ x, γ x)⁻¹) • dilate (idele (.mk0 δ pos.ne')⁻¹ 1) γ with eq
  have s : HasCompactSupport β := (c.comp_homeomorph (.smul (idele (.mk0 δ pos.ne')⁻¹ 1)⁻¹)).mul_left
  have four (ξ) : hat β ξ = (∫ x, γ x)⁻¹ • hat γ (vec (δ⁻¹ • real ξ) (finite ξ)) := by
    rw [eq, map_smul, show hat (dilate _ γ) = _ from transform_dilate _ (toComplex γ), smul_smul, inorm_idele, smul_apply, dilate_apply, inv_inv, idele_smul]
    exact congrArg₂ _ (by simp [abs_of_pos pos]; field) (by simp [hat_eq])
  refine ⟨β, s, fun x => mul_nonneg (by positivity) (p _), by simpa [hat_eq, transform_apply_zero, integral_complex_ofReal, mass.ne'] using four 0, fun x h => ?_, ?_⟩
  · have := supp _ (subset_closure (right_ne_zero_of_mul h))
    simp [real_smul, finite_smul, norm_smul, abs_of_pos pos] at this
    exact this.imp_left fun l => le_of_mul_le_mul_left (far.trans l) pos
  obtain ⟨τ, h⟩ := Scalar.exists_integral σ β.continuous s
  grw [← h _ (.of_le (norm_embed · |>.le)), norm_embed, cheb_eq, add_comm, decay_le (φ := τ) (c := decay (transform (hat τ))) fun x => by
    simpa [hat_eq, transform_transform] using norm_le_decay (transform (hat τ)) (-x)]
  refine small _ fun ξ => (h (eval ξ ∘ₗ hat) (.of_le fun φ => (norm_apply_le _ ξ).trans (decay_hat_le φ))).trans ?_
  rw [smul_apply, reflect_apply, ← vec_neg, ← smul_neg, ← map_neg, ← map_neg, ← four, hat_eq β, transform_apply, ← integral_mul_const]
  congr 1; ext u
  simp [show hat (translate (-u) σ) = modulate _ (hat σ) from transform_translate _ (toComplex σ), dotProduct_comm u]; ring

theorem exists_far_mean (σ : Test (Fin n) ℝ) (m : ∫ x, σ x = 0) (l : σ.level ∣ N) (z : N ≠ 0) (R : ℝ) (e : 0 < ε) :
    ∃ (s : Finset (Fin n → 𝔸)) (p : (Fin n → 𝔸) → ℝ), (∀ x ∈ s, 0 < p x ∧ R ≤ ‖real x‖ ∧ finite x ∈ lattice (Fin n) (N : ℚ)⁻¹) ∧ ∑ x ∈ s, p x = 1 ∧
      cheb (∑ x ∈ s, p x • translate x σ) ≤ ε := by
  classical
  obtain ⟨B, _, _, _, embed, norm_embed⟩ := exists_embed n
  have gauged_embed := Gauged.of_le (norm_embed · |>.le)
  obtain ⟨β, c, pos, one, supp, small⟩ := exists_wide norm_embed σ m l z R (half_pos e)
  let μ := volume.withDensity fun u => (β u).toNNReal
  have meas := β.continuous.measurable.real_toNNReal
  have : IsProbabilityMeasure μ := ⟨by simpa [μ, one] using! (ofReal_integral_eq_lintegral_ofReal β.integrable (.of_forall pos)).symm⟩
  have mem := (convex_convexHull ℝ ((embed <| translate · σ) '' {x | R ≤ ‖real x‖ ∧ finite x ∈ lattice (Fin n) (N : ℚ)⁻¹})).closure.integral_mem (μ := μ)
    (f := fun u => embed (translate (-u) σ)) isClosed_closure
    ((ae_withDensity_iff meas.coe_nnreal_ennreal).2 (.of_forall fun u h => subset_closure (subset_convexHull _ _ ⟨-u, by simpa using supp u fun e => by simp [e] at h, rfl⟩)))
    ((integrable_withDensity_iff_integrable_coe_smul meas).2 (by
      simpa only [Real.coe_toNNReal _ (pos _)] using! (β.continuous.smul ((gauged_embed.continuous σ).comp continuous_neg)).integrable_of_hasCompactSupport c.smul_right))
  simp only [μ, integral_withDensity_eq_integral_smul meas, NNReal.smul_def, Real.coe_toNNReal _ (pos _)] at mem
  obtain ⟨y, mem, near⟩ := Metric.mem_closure_iff.1 mem _ (half_pos e)
  obtain ⟨I, _, y, w, range, -, p, total, rfl⟩ := eq_pos_convex_span_of_mem_convexHull mem
  choose x far eq using Set.range_subset_iff.1 range
  refine ⟨univ.image x, fun u => ∑ i with x i = u, w i, forall_mem_image.2 fun i _ => ⟨sum_pos (fun _ _ => p _) ⟨i, by simp⟩, far i⟩,
    (sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem x) w).trans total, ?_⟩
  rw [sum_image' (fun i => w i • translate (x i) σ) fun i _ => by rw [sum_smul]; exact sum_congr rfl fun j k => by rw [(mem_filter.1 k).2], ← norm_embed]
  simp only [map_sum, map_smul, eq]
  grw [norm_le_of_mem_closedBall (Metric.mem_closedBall'.2 near.le), small, add_halves]

end Test

theorem Exponent.exists_cutoff [NeZero n] (φ : Exponent n) (l : φ.level ∣ N) (z : N ≠ 0) (e : 0 < ε) :
    ∃ σ : Exponent n, σ.level ∣ N ∧ HasCompactSupport σ.val ∧ 0 ∉ tsupport σ.val ∧ cheb (φ.val - σ.val) ≤ ε := by
  let V : Submodule ℝ (Test (Fin n) ℝ) := atLevel _ _ N ⊓ ⟨⟨⟨{φ | HasCompactSupport φ}, .add⟩, .zero⟩, fun _ _ h => .mul_left h⟩
  obtain ⟨f, c, -, one, -⟩ := exists_bump_at (n := n) 0 1 one_ne_zero
  obtain ⟨γ, level, compact, -, pos, far, -⟩ := exists_far_bump n z
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e ((1 + cheb ((∫ x, γ x)⁻¹ • γ)) * (2 + cheb (cell f 0 1)))
  have mend {ψ : Test (Fin n) ℝ} (χ) {t : ℝ} (h : ‖t‖ ≤ cheb (φ.val - ψ)) : cheb (φ.val - (ψ - t • χ)) ≤ (1 + cheb χ) * cheb (φ.val - ψ) := by
    grw [← sub_add, map_add_le_add, map_smul_eq_mul, h]; linarith
  obtain ⟨ψ, m, near⟩ : ∃ ψ ∈ V, cheb (φ.val - ψ) ≤ η := by
    obtain ⟨k, C, -, h⟩ := cheb_le_gauge n
    obtain ⟨s, le⟩ := ((((sums_real φ.val).tendsto_gauge k).const_mul C).eventually_le_const (u := η) (by simpa)).exists
    refine ⟨_, sum_mem fun j _ => ⟨((sums_real φ.val).level j).trans l, HasCompactSupport.mul_left (f' := modulatedWindow j) ?_⟩, (h _).trans le⟩
    exact .of_support_subset_isCompact (isCompact_univ_pi fun i => (isCompact_closedBall (j.1 i / 2 : ℝ) 2⁻¹).prod
      ((Homeomorph.subRight (algebraMap ℚ 𝔸f (j.1 i))).isCompact_preimage.2 isCompact_Zhat)) fun x h i _ => ⟨(mem_Zhat_and_abs_lt_of_wave_ne_zero h i).2.le, (mem_Zhat_and_abs_lt_of_wave_ne_zero h i).1⟩
  obtain ⟨ψ, m, zero, near⟩ : ∃ ψ ∈ V, ψ 0 = 0 ∧ cheb (φ.val - ψ) ≤ (1 + cheb (cell f 0 1)) * η :=
    ⟨ψ - ψ 0 • cell f 0 1, sub_mem m (V.smul_mem _ ⟨by simp, c⟩), by simp [show cell f 0 1 0 = 1 from one.self_of_nhds],
      by grw [mend _ (by simpa using (norm_apply_le (φ.val - ψ) 0).trans (decay_le_cheb _)), near]⟩
  obtain ⟨ψ, m, zero, near⟩ : ∃ ψ ∈ V, (∀ᶠ x in 𝓝 0, ψ x = 0) ∧ cheb (φ.val - ψ) ≤ (2 + cheb (cell f 0 1)) * η := by
    obtain ⟨χ, level, one, le⟩ := exists_small_mul (toComplex ψ) (by simpa) ((level_map_dvd ..).trans m.1) z p
    rw [show χ.mul (toComplex ψ) = toComplex (χ.mul ψ) by ext; simp, ← hat_eq] at le
    refine ⟨ψ - χ.mul ψ, sub_mem m ⟨level_mul_dvd level m.1, HasCompactSupport.mul_left m.2⟩, one.mono fun x h => by simp [h], ?_⟩
    grw [← sub_add, map_add_le_add, near, cheb_eq (χ.mul ψ), decay_le (φ := χ.mul ψ) fun x => by simpa using norm_le_decay (toComplex (χ.mul ψ)) x]; linarith
  have van : ⇑(ψ - (∫ x, ψ x) • (∫ x, γ x)⁻¹ • γ) =ᶠ[𝓝 0] 0 := by
    filter_upwards [zero, notMem_tsupport_iff_eventuallyEq.1 fun h => (far 0 h).1.not_gt (by simp)] with x a b using by simp [a, b]
  refine ⟨⟨_, van.self_of_nhds, by rw [← mass_apply, map_sub, map_smul, map_smul]; simp [pos.ne']⟩, and_assoc.1 ⟨sub_mem m (V.smul_mem _ (V.smul_mem _ ⟨level, compact⟩)),
    notMem_tsupport_iff_eventuallyEq.2 van, ?_⟩⟩
  grw [mend _ (by simpa using ((norm_apply_le _ 0).trans (decay_le_cheb _)).trans (cheb_mirror_le (φ.val - ψ))), near, ← mul_assoc, small]

end Grand
