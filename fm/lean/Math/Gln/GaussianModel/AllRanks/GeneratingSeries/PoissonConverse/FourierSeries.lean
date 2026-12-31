import Gln.GaussianModel.AllRanks.GeneratingSeries.PoissonConverse.AtomicDistributions

noncomputable section

namespace Grand.Series.Converse

open MeasureTheory Filter Topology Finset
open scoped SchwartzMap FourierTransform

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  {b C e : ℕ} {M : ℕ → ℕ} {R N : ℝ} {w w' : (ι → ℝ) → ℝ} {x : ι → ℝ} {P : (ι → ℝ) → B} {V : ℕ → (ι → ℝ) → B}

def fourierSeriesSum (N : ℝ) (P : (ι → ℝ) → B) (η : ι → ℝ) : B :=
  (N ^ Fintype.card ι : ℂ)⁻¹ • ∑' m : ι → ℤ, ee (-(η ⬝ᵥ N⁻¹ • zr m)) • P (N⁻¹ • zr m)

theorem summable_expTwoPiI_smul {α : Type} {f : α → B} (s : Summable fun a => ‖f a‖) (g : α → ℝ) : Summable fun a => ee (g a) • f a :=
  .of_norm (by simpa [norm_smul] using s)

theorem wave_eq_sum (p : 0 < N) {L : ℕ} (n : L ≠ 0) (s : Summable fun m => ‖P ((N * L)⁻¹ • zr m)‖) (η : ι → ℝ) :
    fourierSeriesSum N P η = ∑ c : ι → Fin L, fourierSeriesSum (N * L) P (η + N • zr fun i => c i) := by
  have key (m : ι → ℤ) : ∑ c : ι → Fin L, ee (-((η + N • zr fun i => c i) ⬝ᵥ (N * L)⁻¹ • zr m)) =
      (if ∀ i, (L : ℤ) ∣ m i then (L : ℂ) ^ Fintype.card ι else 0) * ee (-(η ⬝ᵥ (N * L)⁻¹ • zr m)) := by
    have (c : ι → Fin L) : -((N • zr fun i => c i) ⬝ᵥ (N * L)⁻¹ • zr m) = ∑ i, (c i : ℝ) * ((-m i : ℤ) / L) := by
      rw [dotProduct, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by simp; field_simp
    simp only [add_dotProduct, neg_add_rev, expTwoPiI_add₄, this, ← sum_mul, expTwoPiI_sum₂]
    rw [← Fintype.prod_sum fun i (c : Fin L) => ee (c * ((-m i : ℤ) / L))]
    simp only [sum_expTwoPiI n]
    simp [prod_ite_zero]
  simp only [fourierSeriesSum]
  rw [← smul_sum, ← Summable.tsum_finsetSum fun _ _ => summable_expTwoPiI_smul s _]
  simp only [← sum_smul, key]
  symm
  rw [← (smul_right_injective (ι → ℤ) (r := (L : ℤ)) (by simpa)).tsum_eq]
  · have (m : ι → ℤ) : (N * L)⁻¹ • zr ((L : ℤ) • m) = N⁻¹ • zr m := by ext; simp; field_simp
    simp only [this, Pi.smul_apply, smul_eq_mul, dvd_mul_right, implies_true, ite_true, mul_smul, tsum_const_smul'']
    rw [smul_smul]; congr 1; push_cast; rw [mul_pow, mul_inv, inv_mul_cancel_right₀ (by simp [n])]
  · intro m h
    by_cases d : ∀ i, (L : ℤ) ∣ m i
    · exact ⟨fun i => m i / L, funext fun i => Int.mul_ediv_cancel' (d i)⟩
    · exact absurd (by simp [d]) h

variable (ι B) in
theorem lipschitz_norm_wave_sub_wave_le : ∃ d c : ℕ, ∀ {N A : ℝ} {P : (ι → ℝ) → B}, 1 ≤ N → (Summable fun m => ‖P (N⁻¹ • zr m)‖) →
    (∀ m, (1 + ‖zr m‖) ^ d * ‖P (N⁻¹ • zr m)‖ ≤ A) → ∀ x y, ‖fourierSeriesSum N P x - fourierSeriesSum N P y‖ ≤ c * A * ‖x - y‖ := by
  obtain ⟨d, S, s⟩ := exists_summable ι
  refine ⟨d + 1, ⌈S * (8 * Fintype.card ι)⌉₊, fun {N A P} o t l x y => ?_⟩
  have a : 0 ≤ A := le_trans (by positivity) (l 0)
  have p := one_pos.trans_le o
  rw [fourierSeriesSum, fourierSeriesSum, ← smul_sub, norm_smul, ← (summable_expTwoPiI_smul t _).tsum_sub (summable_expTwoPiI_smul t _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by simpa [abs_of_pos p] using inv_le_one_of_one_le₀ (one_le_pow₀ o))).trans
    ((tsum_of_norm_bounded (s.mul_right (8 * Fintype.card ι * ‖x - y‖ * A)) fun m => ?_).trans ?_)
  · have n : ‖N⁻¹ • zr m‖ ≤ 1 + ‖zr m‖ := by
      rw [norm_smul_of_nonneg (by positivity)]; exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ o)).trans (by simp)
    rw [← sub_smul, norm_smul, le_inv_mul_iff₀ (by positivity)]
    grw [norm_expTwoPiI_sub, neg_sub_neg, abs_sub_comm, ← sub_dotProduct, abs_dot_le, n, ← l m]
    exact le_of_eq (by ring)
  · grw [← Nat.le_ceil]; exact le_of_eq (by ring)

theorem integral_smul_wave (p : 0 < N) (s : Summable fun m => ‖P (N⁻¹ • zr m)‖) (d : Den N x) :
    ∫ η in Metric.closedBall 0 (N / 2), ee (η ⬝ᵥ x) • fourierSeriesSum N P η = P x := by
  obtain ⟨a, rfl⟩ := d
  have (η : ι → ℝ) : ee (η ⬝ᵥ N⁻¹ • zr a) • fourierSeriesSum N P η = (N ^ Fintype.card ι : ℂ)⁻¹ • ∑' m, ee (η ⬝ᵥ N⁻¹ • zr (a - m)) • P (N⁻¹ • zr m) := by
    rw [fourierSeriesSum, smul_comm (ee _), ← tsum_const_smul'']
    congr with m
    rw [smul_smul, ← expTwoPiI_add₄, ← sub_eq_add_neg, ← dotProduct_sub, ← smul_sub]
    congr; ext; simp
  simp only [this]
  rw [integral_smul, ← integral_tsum_of_summable_integral_norm]
  · simp only [integral_smul_const, integral_expTwoPiI p, sub_eq_zero, ite_smul, zero_smul]
    rw [tsum_eq_single a fun m n => ite_eq_right n.symm, ite_eq_left rfl, inv_smul_smul₀ (by simp [p.ne'])]
  · exact fun m => ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (Continuous.continuousOn (by fun_prop))
  · simpa [norm_smul] using s.mul_left _

def dual (N : ℕ) (v : (ι → ℝ) → B) (η : ι → ℝ) : B :=
  (N ^ Fintype.card ι : ℂ)⁻¹ • ∑ a : ι → Fin (N ^ 2), ee (-(η ⬝ᵥ (N : ℝ)⁻¹ • zr fun i => a i)) • v ((N : ℝ)⁻¹ • zr fun i => a i)

theorem Primal.fourierSeriesSum_limit_eq_dual (h : Primal b C M R w V) (d : Den (b ^ e) x) : fourierSeriesSum (b ^ e) (limit V) x = dual (b ^ e) (V e) x := by
  have hb := h.base
  have := hasSum_cells (N := b ^ e) (by positivity) (P := limit V) (v := V e) (fun x d => by push_cast at *; exact h.hasSum d)
    (H := fun t => ee (-(x ⬝ᵥ t))) fun t m _ => by
      obtain ⟨a, rfl⟩ := d
      rw [dotProduct_add, neg_add, expTwoPiI_add₄, (expTwoPiI_eq_one (x := -(_ ⬝ᵥ _ • zr m))).2 ⟨-(a ⬝ᵥ m), ?_⟩, mul_one]
      rw [smul_dotProduct, dotProduct_smul, Nat.cast_pow, inv_smul_smul₀ (by positivity)]; simp [dotProduct]
  rw [dual, ← this.tsum_eq, fourierSeriesSum]; push_cast; rfl

theorem Primal.wave_limit_eq_sum (h : Primal b C M R w V) (e f : ℕ) {L : ℕ} (l : L = b ^ f) (η : ι → ℝ) :
    fourierSeriesSum (b ^ e) (limit V) η = ∑ c : ι → Fin L, fourierSeriesSum (b ^ (e + f)) (limit V) (η + (b ^ e : ℝ) • zr fun i => c i) := by
  have hb := h.base
  have q : (b : ℝ) ^ (e + f) = b ^ e * L := by simp [l, pow_add]
  exact q ▸ Converse.wave_eq_sum (by positivity) (by rw [l]; positivity) (q ▸ h.summable (e + f)) η

structure Pair (b C : ℕ) (M : ℕ → ℕ) (R : ℝ) (w w' : (ι → ℝ) → ℝ) (V : ℕ → (ι → ℝ) → B) : Prop extends Primal b C M R w V where
  weight' : Weight R w'
  small' : ∀ {e : ℕ} {x}, R ≤ b ^ e → Den (b ^ e) x → Small M C w' (b ^ e) x (dual (b ^ e) (V e) x)

def spectrum (b : ℕ) (V : ℕ → (ι → ℝ) → B) : (ι → ℝ) → B := limit fun e => fourierSeriesSum (b ^ e) (limit V)
def interp (b : ℕ) (V : ℕ → (ι → ℝ) → B) (x : ι → ℝ) : B := ∫ η, ee (η ⬝ᵥ x) • spectrum b V η

variable (ι B) in
theorem spectrum_le (hb : 2 ≤ b) (C : ℕ) (M : ℕ → ℕ) : ∃ (C' : ℕ) (M' : ℕ → ℕ), ∀ {R w w'} {V : ℕ → (ι → ℝ) → B}, Pair b C M R w w' V → ∀ x K,
    (∀ e : ℕ, R ^ 2 ≤ b ^ e → 2 * ‖x‖ ≤ b ^ e → (b ^ e : ℝ) ^ (K + 1) * ‖fourierSeriesSum (b ^ e) (limit V) x - spectrum b V x‖ ≤ M' K) ∧
      w' x ^ K * ‖spectrum b V x‖ ≤ M' K * (R ^ 2) ^ C' := by
  obtain ⟨d, c, lip⟩ := lipschitz_norm_wave_sub_wave_le ι B
  obtain ⟨A, C', lat⟩ := lattice_le ι B hb C M d
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℕ, ∀ K, k K = K + K * (Fintype.card ι + C) := ⟨_, fun _ => rfl⟩
  obtain ⟨M', u⟩ := periodisations_converge_rapidly ι B hb (C + C') fun K => 2 ^ k K * M (k K) * b ^ (Fintype.card ι + C) + c * A
  refine ⟨C + C', M', fun {R w w' V} h x => u R w' x (fun e => fourierSeriesSum (b ^ e) (limit V)) h.weight' (fun e _ => h.wave_limit_eq_sum e 1 (pow_one b).symm x)
    fun e j r K ρ o far => ?_⟩
  generalize x + zr j = η at *
  have p := one_pos.trans_le o
  have n1 := h.weight.scale.trans r
  obtain ⟨f, lo, hi⟩ := exists_level hb (one_le_pow₀ (n := K) o)
  obtain ⟨t, den, near⟩ := exists_den (N := b ^ (e + f)) (by positivity) η
  have r' : R ≤ b ^ (e + f) := r.trans (pow_le_pow_right₀ (Nat.one_lt_cast.2 hb).le (by omega))
  have one (a : ι → ℤ) : ρ ^ k K * ‖fourierSeriesSum (b ^ (e + f)) (limit V) (t + (b ^ e : ℝ) • zr a)‖ ≤ 2 ^ k K * (M (k K) * (b ^ (e + f) : ℝ) ^ C) := by
    have den : Den (b ^ (e + f)) (t + (b ^ e : ℝ) • zr a) := pow_smul_intVector a ▸ den.add hb _
    have s := h.small' r' den (k K) (max 1 (ρ / 2)) (le_max_left _ _) fun m => max_le (h.weight'.one_le _) <| (div_le_iff₀' two_pos).2 <|
      (far fun i => a i + b ^ f * m i).trans <| h.weight'.slow <| le_trans (mul_le_mul r' (le_of_eq (congrArg _ (by ext; simp; ring))) (norm_nonneg _)
        (by positivity)) near
    grw [h.fourierSeriesSum_limit_eq_dual den, ← s, ← mul_assoc, ← mul_pow, ← le_max_right 1 (ρ / 2), mul_div_cancel₀ _ two_ne_zero]
  have a : ρ ^ K * ‖fourierSeriesSum (b ^ e) (limit V) t‖ ≤ 2 ^ k K * M (k K) * b ^ (Fintype.card ι + C) * (b ^ e : ℝ) ^ C := by
    refine le_of_mul_le_mul_right (a := (ρ ^ K) ^ (Fintype.card ι + C)) ?_ (by positivity)
    calc _ = ρ ^ k K * ‖fourierSeriesSum (b ^ e) (limit V) t‖ := by rw [hk]; ring
      _ ≤ 2 ^ k K * M (k K) * (b ^ e : ℝ) ^ C * (b ^ f : ℝ) ^ (Fintype.card ι + C) := by
        grw [h.wave_limit_eq_sum e f rfl, norm_sum_le, mul_sum]
        exact (sum_le_sum fun a _ => one _).trans_eq (by simp; ring)
      _ ≤ _ := by grw [hi]; exact le_of_eq (by ring)
  have l : ρ ^ K * ‖fourierSeriesSum (b ^ e) (limit V) η - fourierSeriesSum (b ^ e) (limit V) t‖ ≤ c * A * (b ^ e : ℝ) ^ C' := by
    have : ρ ^ K * ‖η - t‖ ≤ 1 := le_trans (by gcongr ?_ * _; exact lo.trans (pow_le_pow_right₀ (Nat.one_lt_cast.2 hb).le (by omega))) near
    grw [lip n1 (h.summable e) (lat h.1 r), mul_left_comm, this]; exact le_of_eq (by ring)
  grw [norm_le_insert' _ (fourierSeriesSum (b ^ e) (limit V) t), mul_add, a, l, pow_le_pow_right₀ n1 (C.le_add_right C'), pow_le_pow_right₀ n1 (C'.le_add_left C)]
  exact le_of_eq (by push_cast; ring)

namespace Pair

variable (h : Pair b C M R w w' V)
include h

theorem falls : Falls (spectrum b V) := fun K =>
  let ⟨_, _, l⟩ := spectrum_le ι B h.base C M
  ⟨_, fun x => h.weight'.pow_le (l h x K).2⟩

theorem continuous_fourierSeriesSum (e : ℕ) : Continuous (fourierSeriesSum (b ^ e) (limit V)) :=
  (continuous_tsum (fun _ => by fun_prop) (h.summable e) fun _ _ => by simp [norm_smul]).const_smul _

theorem continuous : Continuous (spectrum b V) := by
  have hb := h.base
  obtain ⟨_, M', l⟩ := spectrum_le ι B hb C M
  refine TendstoLocallyUniformly.continuous (p := atTop) (Metric.tendstoLocallyUniformly_iff.2 fun ε p x => ?_) (.of_forall h.continuous_fourierSeriesSum)
  refine ⟨_, continuous_norm.continuousAt.eventually (eventually_le_nhds (lt_add_one ‖x‖)), ?_⟩
  have t := (tendsto_level hb).eventually_gt_atTop
  filter_upwards [t (R ^ 2), t (2 * (‖x‖ + 1)), t (M' 0 / ε)] with e r n m y (c : ‖y‖ ≤ _)
  have := (l h y 0).1 e r.le (by linarith)
  rw [zero_add, pow_one, ← dist_eq_norm'] at this
  exact lt_of_mul_lt_mul_left (this.trans_lt ((div_lt_iff₀ p).1 m)) (by positivity)

theorem integrable (x : ι → ℝ) : Integrable fun η => ee (η ⬝ᵥ x) • spectrum b V η := by
  have c := h.continuous
  have := integrable_of_le_of_pow_mul_le (μ := volume) (k := 0) (by simpa using (h.falls 0).choose_spec) (h.falls.pow_le _).choose_spec c.aestronglyMeasurable
  exact this.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (by simp [norm_smul])

theorem interp_eq (d : Den (b ^ e) x) : interp b V x = limit V x := by
  have hb := h.base
  obtain ⟨_, M', l⟩ := spectrum_le ι B hb C M
  refine tendsto_nhds_unique ((aecover_closedBall (x := 0) ((tendsto_level hb).atTop_div_const two_pos)).integral_tendsto_of_countably_generated (h.integrable x))
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ((tendsto_level hb).const_div_atTop (M' (Fintype.card ι) : ℝ))))
  filter_upwards [(tendsto_level hb).eventually_ge_atTop (R ^ 2), eventually_ge_atTop e] with f r le
  have p : (0 : ℝ) < b ^ f := by positivity
  have c := h.continuous_fourierSeriesSum f
  rw [← integral_smul_wave p (h.summable f) (d.mono hb le), norm_sub_rev,
    ← integral_sub (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (Continuous.continuousOn (by fun_prop))) (h.integrable x).integrableOn]
  refine (norm_setIntegral_le_of_norm_le_const (C := M' (Fintype.card ι) / (b ^ f : ℝ) ^ (Fintype.card ι + 1)) measure_closedBall_lt_top fun η m => ?_).trans_eq ?_
  · rw [← smul_sub, norm_smul, norm_expTwoPiI₃, one_mul, le_div_iff₀' (by positivity)]
    exact (l h η _).1 f r (by linarith [mem_closedBall_zero_iff.1 m])
  · rw [Measure.real, Real.volume_pi_closedBall _ (by positivity), ENNReal.toReal_ofReal (by positivity), mul_div_cancel₀ _ two_ne_zero]
    field_simp; ring

end Pair

variable (ι B) in
theorem interp_le (hb : 2 ≤ b) (C : ℕ) (M : ℕ → ℕ) : ∃ C' : ℕ, ∀ K : ℕ, ∃ A : ℝ, ∀ {R w w'} {V : ℕ → (ι → ℝ) → B}, Pair b C M R w w' V → ∀ x,
    w x ^ K * ‖interp b V x‖ ≤ A * R ^ C' := by
  obtain ⟨C', M', l⟩ := spectrum_le ι B hb C M
  obtain ⟨M'', u⟩ := atoms_le ι B hb C M
  obtain ⟨d, i⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure (ι → ℝ)))
  obtain ⟨A, a, lip⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ {R w w'} {V : ℕ → (ι → ℝ) → B}, Pair b C M R w w' V → ∀ x y,
      ‖interp b V x - interp b V y‖ ≤ A * R ^ (d + 1 + 2 * C') * ‖x - y‖ := by
    refine ⟨(∫ x : ι → ℝ, (1 + ‖x‖) ^ (-d : ℝ)) * (8 * Fintype.card ι * 2 ^ (d + 1) * M' (d + 1)), by positivity, fun {R w w' V} h x y => ?_⟩
    rw [interp, interp, ← integral_sub (h.integrable x) (h.integrable y)]
    refine (norm_integral_le_of_norm_le (i.mul_const (8 * Fintype.card ι * ‖x - y‖ * ((2 * R) ^ (d + 1) * (M' (d + 1) * (R ^ 2) ^ C'))))
      (.of_forall fun η => ?_)).trans_eq (by rw [integral_mul_const]; ring)
    rw [← sub_smul, norm_smul, Real.rpow_neg (by positivity), Real.rpow_natCast, le_inv_mul_iff₀ (by positivity)]
    grw [norm_expTwoPiI_sub, ← dotProduct_sub, abs_dot_le, ← h.weight'.pow_le (l h η (d + 1)).2]
    exact le_of_sub_nonneg (le_of_le_of_eq (b := 8 * Fintype.card ι * ‖x - y‖ * ((1 + ‖η‖) ^ d * ‖spectrum b V η‖)) (by positivity) (by ring))
  refine ⟨2 * C + (d + 1 + 2 * C'), fun K => ⟨2 ^ (K + K * (2 * C)) * M'' (K + K * (2 * C)) * b ^ (2 * C) + A, fun {R w w' V} h x => ?_⟩⟩
  have p := h.weight.pos x
  have q := h.weight.scale_pos
  have o := one_le_pow₀ (n := K) (h.weight.one_le x)
  obtain ⟨e, lo, hi⟩ := exists_level hb (one_le_mul_of_one_le_of_one_le h.weight.scale o)
  obtain ⟨t, den, near⟩ := exists_den (N := b ^ e) (by positivity) x
  have r : R ≤ b ^ e := (le_mul_of_one_le_right q.le o).trans lo
  have s : w x ^ K * ‖interp b V t‖ ≤ 2 ^ (K + K * (2 * C)) * M'' (K + K * (2 * C)) * b ^ (2 * C) * R ^ (2 * C) := by
    refine le_of_mul_le_mul_right (a := w x ^ (K * (2 * C))) ?_ (by positivity)
    calc _ ≤ (2 * w t) ^ (K + K * (2 * C)) * ‖limit V t‖ := by
          rw [mul_right_comm, ← pow_add, h.interp_eq den]; gcongr; exact h.weight.slow (le_trans (by gcongr) near)
      _ ≤ _ := by grw [mul_pow, mul_assoc, (u h.1 r den _).2, hi]; exact le_of_eq (by ring)
  have t' : w x ^ K * ‖interp b V x - interp b V t‖ ≤ A * R ^ (d + 1 + 2 * C') := by
    have : w x ^ K * ‖x - t‖ ≤ 1 := le_trans (by gcongr ?_ * _; exact (le_mul_of_one_le_left (by positivity) h.weight.scale).trans lo) near
    grw [lip h, mul_left_comm, this, mul_one]
  grw [norm_le_insert' _ (interp b V t), mul_add, s, t', pow_le_pow_right₀ h.weight.scale ((2 * C).le_add_right (d + 1 + 2 * C')),
    pow_le_pow_right₀ h.weight.scale ((d + 1 + 2 * C').le_add_left (2 * C))]
  exact le_of_eq (by ring)

theorem Pair.exists_schwartz (h : Pair b C M R w w' V) :
    ∃ F : 𝓢(EuclideanSpace ℝ ι, B), (∀ x, F x = interp b V x) ∧ ∀ x, 𝓕 F x = spectrum b V x := by
  have falls {f : (ι → ℝ) → B} (d : Falls f) : Falls fun x : EuclideanSpace ℝ ι => f x := fun k => by
    obtain ⟨A, p, a⟩ := (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.bound
    obtain ⟨M, l⟩ := d k
    refine ⟨(1 + A) ^ k * M, fun x => ?_⟩
    grw [← l x, ← mul_assoc, ← mul_pow]
    gcongr
    nlinarith [show ‖x‖ ≤ _ from a x, norm_nonneg x.ofLp]
  have eq : 𝓕⁻ (fun x : EuclideanSpace ℝ ι => spectrum b V x) = fun x : EuclideanSpace ℝ ι => interp b V x := funext fun x => by
    rw [Real.fourierInv_eq, interp, ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).integral_comp']
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, ee, Circle.smul_def]
  obtain ⟨C', l⟩ := interp_le ι B h.base C M
  obtain ⟨F, a, c⟩ := Converse.exists_schwartz (g := fun x : EuclideanSpace ℝ ι => spectrum b V x) (h.continuous.comp (by fun_prop)) (falls h.falls)
    (eq ▸ falls fun K => (l K).elim fun A a => ⟨_, fun x => h.weight.pow_le (a h x)⟩)
  exact ⟨F, congrFun (a.trans eq), congrFun c⟩

end Grand.Series.Converse
