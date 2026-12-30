import Gln.GaussianModel.FiniteCovers.Converse.Boxes.MarkingSequences
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon
import Gln.GaussianModel.Foundations.Motives.Boxes.ThinMarks
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory ProbabilityTheory Set Filter Topology Real Entropy
open GaussianFoundations.Motives.Boxes (gauss4 gauss4_nonneg lintegral_gauss4)

variable {L : Lin} [World L] {n : ℕ} {y z : L.SubspaceFlag} {B a ε o : ℝ}

def scaled (n : ℕ) (y : L.SubspaceFlag) : L.SubspaceFlag := (√n)⁻¹ • y

theorem pair_scaled_right (n) (y z : L.SubspaceFlag) : pair y (scaled n z) = (√n)⁻¹ * pair y z := pair_smul_right _ _ (by positivity)

theorem pair_scaled (n) (y z : L.SubspaceFlag) : pair (scaled n y) (scaled n z) = pair y z / n := by
  rw [pair_scaled_right, Flag.pair_comm, pair_scaled_right, Flag.pair_comm, ← mul_assoc, ← mul_inv, mul_self_sqrt n.cast_nonneg, inv_mul_eq_div]

theorem norm_scaled_sq (n) (y : L.SubspaceFlag) : ‖scaled n y‖ ^ 2 = ‖y‖ ^ 2 / n := by simp only [← pair_self, pair_scaled]

theorem d2_scaled (n) (y z : L.SubspaceFlag) : d2 (scaled n y) (scaled n z) = (√n)⁻¹ * d2 y z := d2_smul _ _ (by positivity)

theorem scaled_add (n) (y z : L.SubspaceFlag) : scaled n (y + z) = scaled n y + scaled n z := Flag.smul_add _ _ (by positivity)

theorem momentLE_scaled (h : y.MomentLE B) (n) : (scaled n y).MomentLE (B / n ^ 2) :=
  (momentLE_smul h (by positivity)).mono (by rw [inv_pow, pow_mul _ 2 2, sq_sqrt n.cast_nonneg, inv_mul_eq_div])

theorem momentLE_gauss (h : y.law = gaussianReal 0 a.toNNReal) (p : 0 ≤ a) (l : a ≤ B * n) : (scaled n y).MomentLE (B ^ 2 * gauss4) := by
  have := gauss4_nonneg
  refine (momentLE_scaled (B := a ^ 2 * gauss4) ?_ n).mono (div_le_of_le_mul₀ (by positivity) (by positivity) (by grw [l]; linarith))
  rw [MomentLE, h, lintegral_gauss4, coe_toNNReal _ p]

theorem blind_eventually_neg_le_pair_scaled {C : Constants L} (G : Gauss C) (B A : ℝ) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ {Ω α β : Type} [Fintype Ω] (M : Model G Ω)
    {k : Ω → α} {k' : Ω → β}, ent k ≤ B * n → given k k' ≤ A * √n → -ε ≤ pair (scaled n (M.flag k)) (scaled n (M.neg k')) := by
  filter_upwards [(tendsto_root.const_mul_atTop (pow_pos p 2)).eventually_ge_atTop (B * A), eventually_gt_atTop 0] with n l q Ω α β _ M k k' a b
  rw [pair_scaled, le_div_iff₀ (by positivity), neg_mul]
  refine le_trans (neg_le_neg (sqrt_le_iff.2 ⟨by positivity, (mul_le_mul a b (given_nonneg ..) ((ent_nonneg _).trans a)).trans ?_⟩)) (M.le_pair_flag_neg k k')
  grw [mul_mul_mul_comm, l, mul_mul_mul_comm, mul_self_sqrt n.cast_nonneg]; linarith

variable [Sheaves L] [Places L] {Z Z' : Flow} (S : Scene L Z) {w : C(GalQ, ℝ)}

def offsetWeight (w : C(GalQ, ℝ)) (o : ℝ) (ζ : Z) : ℝ := max (1 - |Z.pos ζ - o|) 0 * w (S.T.galois ζ)

@[fun_prop] theorem continuous_offsetWeight (w o) : Continuous (offsetWeight S w o) := by unfold offsetWeight; fun_prop

variable {S} in
theorem abs_sub_le_one_of_offsetWeight_ne_zero {ζ} (h : offsetWeight S w o ζ ≠ 0) : |Z.pos ζ - o| ≤ 1 := not_lt.1 fun l => h (by simp [offsetWeight, l.le])

@[fun_prop] theorem confined_tentFunction (w o) : Confined (offsetWeight S w o) :=
  ⟨⟨by fun_prop, 1 * ‖w‖, fun _ => (abs_mul ..).trans_le (mul_le_mul (by simp [abs_of_nonneg]) (w.norm_coe_le_norm _) (abs_nonneg _) zero_le_one)⟩,
    1 + |o|, fun _ h => by have := abs_sub_le_one_of_offsetWeight_ne_zero h; grind⟩

theorem offsetWeight_nonneg (p : 0 ≤ w) (o ζ) : 0 ≤ offsetWeight S w o ζ := mul_nonneg (le_max_right ..) (p _)

theorem offsetWeight_le_norm (p : 0 ≤ w) (o ζ) : offsetWeight S w o ζ ≤ ‖w‖ := (mul_le_of_le_one_left (p _) (by simp)).trans (w.apply_le_norm _)

theorem integral_offsetWeight_pos (p : 0 ≤ w) {σ} (h : w σ ≠ 0) : 0 < ∫ ζ, offsetWeight S w 0 ζ := by
  obtain ⟨ζ, rfl⟩ := S.T.surjective σ
  exact (continuous_offsetWeight ..).integral_pos_of_hasCompactSupport_nonneg_nonzero (confined_tentFunction ..).hasCompactSupport (offsetWeight_nonneg S p 0)
    (x := ζ * Z.real (-Z.pos ζ)) (by simpa [offsetWeight, Packets.galois_real])

theorem total_tent_translate (w o z) : S.T.total (offsetWeight S w o) z = S.T.total (offsetWeight S w 0) (z * Z.real o) := by
  simp only [Frobenius.total, offsetWeight, Z.pos_mul, Z.pos_inv, Z.pos_real, map_mul, map_inv, Packets.galois_real, mul_one,
    neg_add, sub_eq_add_neg, neg_zero, add_zero, add_assoc]

theorem eventually_total (w) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ o z, √n ≤ Z.pos z + 1 + o → |S.T.total (offsetWeight S w o) z - ∫ ζ, offsetWeight S w 0 ζ| ≤ ε := by
  have := eventually_comap.1 (Metric.tendsto_nhds.1 (S.T.tendsto_total (confined_tentFunction S w 0) (.of_forall fun _ => by fun_prop)) ε p)
  filter_upwards [(tendsto_atTop_add_const_right _ (-1) tendsto_root).eventually (eventually_forall_ge_atTop.2 this)] with n h o z l
  rw [total_tent_translate]; exact (h (Z.pos z + o) (by linarith) _ (by simp)).le

variable {Ω : Type} [Fintype Ω]

def marks (M : Model S.G Ω) (n : ℕ) (w : C(GalQ, ℝ)) (o : ℝ) (k : Z → Ω → ℕ) (ζ : Z) : L.SubspaceFlag := offsetWeight S w o ζ • scaled n (M.flag (k ζ))

theorem const_scaled (h : y.In S.ConstW) (n) : (scaled n y).In S.ConstW := h.smul S.isLat _

theorem neutral_of_const (h : y.In S.ConstW) : y.In (Neutral ·) := fun t => S.c.C.neutral (h t).1

variable (M : Model S.G Ω) {k : Z → Ω → ℕ}

omit [Fintype Ω] in
theorem const_flag {α : Type} (k : Ω → α) (n) : (scaled n (M.flag k)).In S.ConstW := const_scaled S (fun t => ⟨M.const_flag k t, M.on_flag k t⟩) n

omit [Fintype Ω] in
theorem const_neg {α : Type} (k : Ω → α) (n) : (scaled n (M.neg k)).In S.ConstW := const_scaled S (fun t => ⟨M.const_neg k t, M.on_neg k t⟩) n

theorem bddFlags_flag (h : Measurable k) (n) : BddFlags fun ζ => scaled n (M.flag (k ζ)) :=
  .smul ⟨(SqMeasurable.of_countable fun k : Ω → ℕ => M.flag k).comp h, √(ent (id : Ω → Ω)),
    fun _ => (M.norm_flag _).trans_le (sqrt_le_sqrt (ent_mono fun _ _ => congrArg _))⟩ (.const _)

theorem marked_marks (h : Measurable k) (n w o) : Marked (marks S M n w o k) := (confined_tentFunction S w o).marked (bddFlags_flag S M h n)

theorem le_pair_marks (h : Measurable k) (p : 0 ≤ w) (c : y.In S.ConstW) (t) {z : Z}
    (l : ∀ P θ, S.T.InClass P θ → |Z.pos (θ * z⁻¹) - o| ≤ 1 → a ≤ pair (scaled n (M.flag (k (θ * z⁻¹)))) y) :
    S.T.total (offsetWeight S w o) z * a ≤ pair (S.T.avg (marks S M n w o k) t z) y := by
  have m := marked_marks S M h n w o
  rw [← S.T.total_mul_const]
  refine le_trans (integral_mono_ae (S.T.integrable_total ((confined_tentFunction S w o).mul (.const a)) z) (S.T.integrable_total (m.pair (.const y)) z)
    (ae_weights.2 fun P => (Packets.ae_inClass S.T P).mono fun v i => ?_)) (S.T.le_pair_avg m t z (neutral_of_const S c))
  simp only [marks, pair_smul_left _ _ (offsetWeight_nonneg S p ..)]
  by_cases e : offsetWeight S w o (S.T.θ (P, v) * z⁻¹) = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (l P _ i (abs_sub_le_one_of_offsetWeight_ne_zero e)) (offsetWeight_nonneg S p ..)

omit [Fintype Ω] in
theorem family {q : Onto Z Z'} {H : ℕ → Subgroup GalQ} {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (M : ∀ n, Model S.G (Ω n)) {o : ℕ → ℝ}
    {k : ∀ n, Z → Ω n → ℕ} (p : 0 ≤ w) (meas : ∀ n, Measurable (k n)) (size : ∀ n ζ, ent (k n ζ) ≤ B * n)
    (tame : ∀ᶠ n : ℕ in atTop, Tame (n ^ 3 : ℕ) (H n) ∧ ∀ σ, ∀ τ ∈ H n, w (σ * τ) = w σ)
    (steady : ∀ᶠ n : ℕ in atTop, ∃ E, MeasurableSet E ∧ volume E ≤ .ofReal (exp (-n ^ 2)) ∧ ∀ ζ ∉ E, |Z.pos ζ - o n| ≤ 1 →
      ∀ u, dist (q u) 1 ≤ exp (-n ^ 3) → S.T.galois u ∈ H n → k n (ζ * u) = k n ζ) : Family S q H o fun n => marks S (M n) n w (o n) (k n) := by
  have mom (n ζ) := momentLE_gauss ((M n).law_flag (k n ζ)) (ent_nonneg _) (size n ζ)
  have norm (n ζ) := le_sqrt_of_sq_le (Averages.sq_norm_le (mom n ζ))
  have A₀ := sqrt_nonneg (max (B ^ 2 * gauss4) 0 + 1)
  generalize √(max (B ^ 2 * gauss4) 0 + 1) = A at norm A₀
  have t := offsetWeight_nonneg S p
  have const (n ζ) : (marks S (M n) n w (o n) (k n) ζ).In S.ConstW := (const_flag S _ _ n).smul S.isLat _
  have m (n) : IsMarking (‖w‖ ^ 4 * (B ^ 2 * gauss4)) 1 fun ζ => marks S (M n) n w (o n) (k n) (ζ * Z.real (o n)) :=
    ⟨((marked_marks S _ (meas n) ..).translate _).measurable, fun _ => neutral_of_const S (const n _),
      fun _ => by rw [marks, mean_smul _ (t ..), scaled, mean_smul _ (by positivity), Model.mean_flag, mul_zero, mul_zero],
      fun _ => (momentLE_smul (mom ..) (t ..)).mono (by have := gauss4_nonneg; gcongr; exacts [t .., offsetWeight_le_norm S p ..]),
      fun {ζ} h => by simpa using abs_sub_le_one_of_offsetWeight_ne_zero (S := S) (w := w) (o := o n) (ζ := ζ * Z.real (o n)) fun e => h (by simp [marks, e])⟩
  refine ⟨?_, _, m⟩
  have big := tendsto_natCast_atTop_atTop (R := ℝ).comp tendsto_cube
  filter_upwards [tame, steady, big.eventually_ge_atTop (‖w‖ ^ 4 * (B ^ 2 * gauss4)), (tendsto_log_atTop.comp big).eventually_ge_atTop 1,
    tendsto_root.eventually_ge_atTop 2, tendsto_root.eventually_ge_atTop (‖w‖ * A * 6)] with n ⟨a, b⟩ ⟨E, e, v, s⟩ c d two six
  set U := Z.pos ⁻¹' Icc (o n - 2) (o n + 2)
  have u : MeasurableSet U := measurableSet_Icc.preimage (by fun_prop)
  have vol : volume U = 4 := by rw [Z.measurePreserving_pos.measure_preimage measurableSet_Icc.nullMeasurableSet]; norm_num
  have i := (integrableOn_const (C := exp (-n ^ 2)) (s := U) (μ := volume) (by simp [vol])).integrable_indicator u
  have j := (integrableOn_const (C := (2 : ℝ)) (ne_top_of_le_ne_top (by simp) v)).integrable_indicator e
  refine ⟨{ m n with moment := fun ζ => ((m n).moment ζ).mono c, support := fun h => ((m n).support h).trans d }, a, const n,
    fun ζ => ‖w‖ * A * (U.indicator (fun _ => exp (-n ^ 2)) ζ + E.indicator (fun _ => 2) ζ), (i.add j).const_mul _, ?_, fun ζ x near mem => ?_⟩
  · rw [integral_const_mul, integral_add i j, integral_indicator_const _ u, integral_indicator_const _ e, measureReal_def, vol, smul_eq_mul, smul_eq_mul]
    grw [show volume.real E ≤ _ from ENNReal.toReal_le_of_le_ofReal (exp_pos _).le v]
    calc _ = ‖w‖ * A * 6 * exp (-n ^ 2) := by norm_num; ring
      _ ≤ exp √n * exp (-n ^ 2) := by gcongr; linarith [add_one_le_exp √n]
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp, Nat.cast_pow, pow_succ _ 2, sqrt_mul (by positivity), sqrt_sq n.cast_nonneg]
        have := sq_sqrt n.cast_nonneg
        generalize √n = r at *
        rw [← this]; nlinarith [mul_le_mul_of_nonneg_left two (pow_nonneg (zero_le_two.trans two) 3), mul_le_mul_of_nonneg_left two (sq_nonneg r)]
  replace near : dist (q x) 1 ≤ exp (-n ^ 3) := mod_cast near
  have one : (1 : ℝ) ≤ n := one_le_sqrt.1 (by linarith)
  have pos : |Z.pos x| ≤ exp (-n ^ 2) := le_trans (by simpa [q.pos_hom] using Z'.abs_pos_sub_le (q x) 1) (near.trans (by gcongr; norm_num))
  have : exp (-n ^ 2) ≤ 1 := by simp
  refine (d2_triangle _ (offsetWeight S w (o n) ζ • scaled n ((M n).flag (k n (ζ * x)))) _).trans ((add_le_add ?_ ?_).trans (mul_add ..).ge)
  · rw [marks, d2_smul_smul _ (t ..) (t ..), offsetWeight, offsetWeight, map_mul, b _ _ mem, ← sub_mul, abs_mul, mul_assoc, mul_comm, Z.pos_mul]
    refine mul_le_mul (mul_le_mul (w.norm_coe_le_norm _) (norm ..) (Flag.norm_nonneg _) (by positivity)) ?_ (abs_nonneg _) (by positivity)
    refine le_indicator_apply (fun _ => le_trans ((abs_max_sub_max_le_abs ..).trans (by
      rw [sub_sub_sub_cancel_left]; exact (abs_abs_sub_abs_le_abs_sub ..).trans (by simp))) pos) fun (m : ¬(_ ≤ Z.pos ζ ∧ Z.pos ζ ≤ _)) => ?_
    have l := pos.trans this
    generalize Z.pos ζ = a, Z.pos x = b at l m; clear * - l m; grind (splits := 40)
  · rw [marks, d2_smul _ _ (t ..)]
    by_cases m : ζ ∈ E
    · exact (mul_le_mul (offsetWeight_le_norm S p ..) ((d2_le_norm_add ..).trans (add_le_add (norm ..) (norm ..))) (d2_nonneg ..) (by positivity)).trans_eq (by simp [m]; ring)
    · by_cases z : offsetWeight S w (o n) ζ = 0
      · simp [m, z]
      · simp [m, s ζ m (abs_sub_le_one_of_offsetWeight_ne_zero z) x near mem]

theorem exists_grid {X : Type*} [MeasurableSpace X] (μ : Measure X) {s : ℕ} {f : X → Fin s → ℝ} (m : Measurable f) {A : Set X} (a : MeasurableSet A)
    {K : ℕ} (p : 0 < K) : ∃ r : X → Fin s → ℤ, Measurable r ∧ (∀ x i, |r x i - f x i| ≤ 1) ∧ ∃ E, MeasurableSet E ∧ K * μ E ≤ s * μ A ∧
      ∀ x ∉ E, x ∈ A → ∀ y, (∀ i, |f y i - f x i| ≤ 1 / 2 / K) → r y = r x := by
  let g (k : ℕ) (x i) : ℤ := ⌊f x i + k / K⌋
  let E (k : ℕ) (i) := A ∩ {x | g k x i < g (k + 1) x i}
  have e (k i) : MeasurableSet (E k i) := a.inter (measurableSet_lt (by fun_prop) (by fun_prop))
  have sum (i) : ∑ k ∈ .range K, μ (E k i) ≤ μ A := by
    rw [← measure_biUnion_finset _ fun k _ => e k i]
    · exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
    refine fun k u l v n => disjoint_left.2 fun x b c => ?_
    have mono : Monotone (g · x i) := fun _ _ _ => Int.floor_le_floor (by gcongr)
    have : g K x i = g 0 x i + 1 := by simp [g, p.ne']
    have := @mono 0 k; have := @mono 0 l; have := @mono (k + 1) l; have := @mono (l + 1) k; have := @mono (k + 1) K; have := @mono (l + 1) K
    have b : g k x i < _ := b.2; have c : g l x i < _ := c.2
    simp only [Finset.coe_range, mem_Iio] at *; omega
  obtain ⟨k, l, h⟩ := Finset.exists_min_image (.range K) (fun k => ∑ i, μ (E k i)) ⟨0, by simpa⟩
  have mem : ((k + 1 / 2) / K : ℝ) ∈ Icc 0 1 := ⟨by positivity, div_le_one_of_le₀
    (by linarith [show (k + 1 : ℝ) ≤ K from mod_cast Finset.mem_range.1 l]) K.cast_nonneg⟩
  refine ⟨fun x i => ⌊f x i + (k + 1 / 2) / K⌋, by fun_prop, fun x i => abs_le.2 ?_, ⋃ i, E k i, .iUnion (e k), ?_, fun x n b y d => funext fun i => ?_⟩
  · constructor <;> linarith [mem.1, mem.2, Int.floor_le (f x i + (k + 1 / 2) / K), Int.lt_floor_add_one (f x i + (k + 1 / 2) / K)]
  · have := (Finset.sum_le_sum h).trans (Finset.sum_comm.trans_le (Finset.sum_le_sum fun i _ => sum i))
    grw [measure_iUnion_fintype_le]; simpa using this
  · have c : g (k + 1) x i ≤ g k x i := not_lt.1 fun l => n (mem_iUnion.2 ⟨i, b, l⟩)
    have key {t} (l : |t - f x i| ≤ 1 / 2 / K) : ⌊t + (k + 1 / 2) / K⌋ = g k x i := by
      have := abs_le.1 l
      refine le_antisymm (le_trans (Int.floor_le_floor ?_) c) (Int.floor_le_floor ?_) <;> push_cast <;> ring_nf at this ⊢ <;> linarith
    exact (key (d i)).trans (key (by simp; positivity)).symm

end FiniteCoverTheory.Converse.Boxes
