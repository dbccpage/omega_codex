import Gln.GaussianModel.FiniteCovers.Rigidity.Coherence
import Gln.GaussianModel.FiniteCovers.Rigidity.LipschitzFunctions
import Gln.GaussianModel.FiniteCovers.Rigidity.Frames

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real Matrix

variable {Z : Flow} {ι : Type} {ℓ A C N n m : ℕ} {d : Z → ℝ} {W : Loads Z ι} {μ : ι → ℕ}

structure Fits (ℓ : ℕ) (d : Z → ℝ) (A C : ℕ) (W : Loads Z ι) (μ : ι → ℕ) (N n : ℕ) : Prop where
  digits : NeZero N
  card : W.index.card ≤ n ^ A
  price : W.price ∈ Set.Icc (1 : ℝ) (n ^ A)
  support : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → |Z.pos ζ| ≤ A
  steady : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∃ e : Z → ℝ, Integrable e ∧ ∫ ζ, e ζ ≤ n ^ A * r ∧
    ∀ i ∈ W.index, ∀ ζ u, d u ≤ r → |Z.pos u| ≤ r → |W.κ i (ζ * u) - W.κ i ζ| ≤ e ζ
  size : ∀ i ∈ W.index, ℓ ^ N * μ i ≤ exp (n / C)

theorem Fits.mono (h : Fits ℓ d A C W μ N n) (l : n ≤ m) : Fits ℓ d A C W μ N m :=
  ⟨h.digits, h.card.trans (by gcongr), ⟨h.price.1, h.price.2.trans (by gcongr)⟩, h.support,
    fun r p => (h.steady r p).imp fun _ k => ⟨k.1, k.2.1.trans (by have := p.1; gcongr), k.2.2⟩, fun i k => (h.size i k).trans (by gcongr)⟩

namespace Ladder

theorem isCompact_setOf_abs_pos_le (Z : Flow) (B : ℝ) : IsCompact {ζ : Z | |Z.pos ζ| ≤ B} := by
  refine (((isCompact_closedBall 0 B).image Z.continuous_real).mul Z.isCompact_ker).of_isClosed_subset (isClosed_le (by fun_prop) (by fun_prop))
    fun ζ h => ⟨_, ⟨_, by simpa using h, rfl⟩, _, Z.pos_phase ζ, Z.real_mul_phase ζ⟩

theorem exists_integrable_eq_one_of_abs_pos_le (Z : Flow) (B : ℝ) : ∃ e : Z → ℝ, Integrable e ∧ (∀ ζ, 0 ≤ e ζ) ∧ ∀ ζ, |Z.pos ζ| ≤ B → e ζ = 1 :=
  ⟨{ζ : Z | |Z.pos ζ| ≤ B}.indicator fun _ => 1, (integrableOn_const (isCompact_setOf_abs_pos_le Z B).measure_ne_top).integrable_indicator
    (isCompact_setOf_abs_pos_le Z B).measurableSet, Set.indicator_nonneg (by simp), fun _ h => by simp [h]⟩

theorem abs_pos_le {Z' : Flow} (q : Z.Hom Z') (u) : |Z.pos u| ≤ dist (q u) 1 := by simpa using Z'.abs_pos_sub_le (q u) 1

theorem isGauge_pos : IsGauge (|Z.pos ·|) :=
  let ⟨_, ⟨Z', l, q, _⟩, _⟩ := smooth_pos (Z := Z); ⟨Z', l, q, 1, by simp [abs_pos_le]⟩

theorem exists_row_le (M : Frame Z) (A : ℝ) : ∃ B ≥ 0, ∀ ζ, |Z.pos ζ| ≤ A → ‖M.row ζ‖ ≤ B :=
  let ⟨B, b⟩ := (isCompact_setOf_abs_pos_le Z A).exists_bound_of_continuousOn M.continuous_row.continuousOn
  ⟨|B|, abs_nonneg B, fun ζ h => (b ζ h).trans (le_abs_self B)⟩

theorem exists_row_gauge (M : Frame Z) : ∃ d, IsGauge d ∧ ∀ A : ℝ, ∃ B ≥ 0, ∀ ζ u r, |Z.pos ζ| ≤ A → d u ≤ r → r ≤ 1 →
    ‖M.row (ζ * u) - M.row ζ‖ ≤ B * r := by
  obtain ⟨Z', _, q, C, one, -, -, l⟩ := M.exists_linear
  refine ⟨fun u => dist (q u) 1, ⟨Z', ‹_›, q, 1, by simp⟩, fun A => ?_⟩
  obtain ⟨B, p, b⟩ := exists_row_le M A
  refine ⟨M.D * B * C, by positivity, fun ζ u r s h k => ?_⟩
  have : 0 ≤ r := dist_nonneg.trans h
  rw [show M.row (ζ * u) - M.row ζ = M.row ζ ᵥ* (M.ρ u - 1) by simp [M.row_mul, vecMul_sub], mul_assoc]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (abs_dot_le _ _).trans ?_
  gcongr
  · exact b ζ s
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (l u ((abs_pos_le q u).trans (h.trans k)) i j).trans (by gcongr)

theorem tendsto_gauss (a : ℝ) {b : ℝ} (p : 0 < b) : Tendsto (fun s => exp (a * s - b * s ^ 2)) atTop (𝓝 0) :=
  (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-a) (tendsto_id.const_mul_atTop p)))).congr
    fun s => congrArg exp (by simp only [id]; ring)

theorem eventually_far (K : ℕ) : ∀ᶠ n : ℕ in atTop, log (n ^ K : ℕ) ^ 2 ≤ (n : ℝ) ^ (4⁻¹ : ℝ) := by
  filter_upwards [Motives.eventually_far one_pos (a := 4⁻¹) (by simp), eventually_log_ge K] with n h k
  calc _ = (K * log n) ^ 2 := by simp
    _ ≤ (log n * log n) ^ 2 := by gcongr
    _ ≤ _ := by unfold Far at h; linarith

end Ladder
open Ladder

theorem eventually_steady {κ : Z → ℝ} (k : Confined κ) (h : ∀ ζ u, dist (κ (ζ * u)) (κ ζ) ≤ d u) : ∃ e : Z → ℝ, Integrable e ∧ (∀ ζ, 0 ≤ e ζ) ∧
    ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ ζ u, d u ≤ r → |Z.pos u| ≤ r → |κ (ζ * u) - κ ζ| ≤ e ζ * r := by
  obtain ⟨B, b⟩ := k.support
  obtain ⟨e, i, p, o⟩ := exists_integrable_eq_one_of_abs_pos_le Z (B + 1)
  refine ⟨e, i, p, fun r m ζ u a l => ?_⟩
  by_cases s : |Z.pos ζ| ≤ B + 1
  · rw [o ζ s, one_mul]; exact (h ζ u).trans a
  · have x := b ζ; have y := b (ζ * u); have := m.2; rw [Z.pos_mul] at y
    rw [show κ ζ = 0 by grind, show κ (ζ * u) = 0 by grind]; simpa using mul_nonneg (p ζ) m.1.le

def IsSteady (κ : Z → ℝ) : Prop := ∃ d B, IsGauge d ∧ ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∃ e : Z → ℝ, Integrable e ∧ ∫ ζ, e ζ ≤ B * r ∧
  ∀ ζ u, d u ≤ r → |Z.pos u| ≤ r → |κ (ζ * u) - κ ζ| ≤ e ζ

theorem Smooth.isSteady {κ : Z → ℝ} (h : Smooth κ) (k : Confined κ) : IsSteady κ :=
  let ⟨d, g, h⟩ := h; let ⟨_, i, _, l⟩ := eventually_steady k h
  ⟨d, _, g, fun r m => ⟨_, i.mul_const r, (integral_mul_const ..).le, l r m⟩⟩

theorem isSteady_indicator_band (ξ : ℝ) : IsSteady ((unitBand Z ξ).indicator fun _ => 1) := by
  refine ⟨_, 4, isGauge_pos, fun r m => ?_⟩
  let e (a : ℝ) : Z → ℝ := (Z.pos ⁻¹' Set.Icc (a - r) (a + r)).indicator fun _ => 1
  have v a : volume (Z.pos ⁻¹' Set.Icc (a - r) (a + r)) = .ofReal (r + r) := by
    rw [Z.measurePreserving_pos.measure_preimage nullMeasurableSet_Icc]; simp
  have s a : MeasurableSet (Z.pos ⁻¹' Set.Icc (a - r) (a + r)) := Z.continuous_pos.measurable measurableSet_Icc
  have i a : Integrable (e a) := (integrableOn_const (v a ▸ ENNReal.ofReal_ne_top)).integrable_indicator (s a)
  have k a : ∫ ζ, e a ζ = r + r := by rw [integral_indicator_const _ (s a), Measure.real, v]; simpa using m.1.le
  refine ⟨fun ζ => e ξ ζ + e (ξ + 1) ζ, (i _).add (i _), by rw [integral_add (i _) (i _), k, k]; linarith, fun ζ u _ l => ?_⟩
  simp only [e, Set.indicator, unitBand, Set.mem_preimage, Set.mem_Icc, Set.mem_Ico, Z.pos_mul]; grind

theorem IsSteady.exists_fits {κ : Z → ℝ} (h : IsSteady κ) (k : Confined κ) : ∃ d, IsGauge d ∧ ∀ᶠ A in atTop, ∀ᶠ n in atTop,
    ∀ ⦃ι ℓ C N⦄ ⦃W : Loads Z ι⦄ ⦃μ : ι → ℕ⦄, 0 < N → (∀ i ∈ W.index, W.κ i = κ) → W.index.card ≤ n ^ A → W.price ∈ Set.Icc (1 : ℝ) (n ^ A) →
      (∀ i ∈ W.index, (ℓ : ℕ) ^ N * μ i ≤ exp (n / (C : ℕ))) → Fits ℓ d A C W μ N n := by
  obtain ⟨d, E, g, h⟩ := h; obtain ⟨B, b⟩ := k.support
  refine ⟨d, g, ?_⟩
  filter_upwards [eventually_cast_ge B, eventually_ne_atTop 0] with A a p
  filter_upwards [eventually_cast_ge E] with n v ι ℓ C N W μ z w c q s
  exact ⟨.of_pos z, c, q, fun i m ζ n => (b ζ (w i m ▸ n)).trans a, fun r m => (h r m).imp fun _ l =>
    ⟨l.1, l.2.1.trans (mul_le_mul_of_nonneg_right (v.trans (mod_cast Nat.le_self_pow p n)) m.1.le), fun i k => w i k ▸ l.2.2⟩, s⟩

variable {L : Lin} [World L] [Fact ℓ.Prime] {R : Digits L ℓ} (M : Frame Z) (c : Entropy.Leads R)

structure Gentle (d : Z → ℝ) (W : Loads Z ι) (N n : ℕ) (δ : ι → Z → Controls ℓ → UnitAddCircle) : Prop extends IsShift δ where
  le : ∀ i ∈ W.index, ∀ ζ u x, ∀ r > 0, d u ≤ r → ℓ ^ N * dist (δ i (ζ * u) x) (δ i ζ x) ≤ exp n * r

omit [Fact ℓ.Prime] in
theorem Gentle.zero : Gentle (ℓ := ℓ) d W N n 0 := ⟨.zero, fun _ _ _ _ _ _ _ _ => by simp; positivity⟩

theorem Frame.exists_fine (g : IsGauge d) (A : ℕ) : ∃ (Z' : Flow) (_ : Linear Z') (q : Onto Z Z'), ∃ K ≠ 0, ∀ᶠ n in atTop,
    ∀ ⦃ι C N⦄ ⦃W : Loads Z ι⦄ ⦃μ δ⦄, Fits ℓ d A C W μ N n → Gentle d W N n δ → ∀ m ≤ n + 1, W.Fine q (n ^ K) (M.marks c μ N m δ) := by
  obtain ⟨d', g', b⟩ := exists_row_gauge M; obtain ⟨B, _, b⟩ := b A
  obtain ⟨e, ⟨Z', _, q, Q, _, k⟩, l⟩ := exists_gauge (d := ![d, d', (|Z.pos ·|)]) (by simp [Fin.forall_fin_succ, g, g', isGauge_pos])
  obtain ⟨v, iv, pv, ov⟩ := exists_integrable_eq_one_of_abs_pos_le Z A
  have : 0 ≤ ∫ ζ, v ζ := integral_nonneg pv
  let r (s : ℝ) := Q * exp (-s ^ 2)
  let w (s : ℝ) := perturbationRadius c ((M.D * B * ℓ + 1) * Q * exp ((1 + ℓ) * s - s ^ 2))
  have t : Tendsto (fun s => exp (A * s) * (r s + (∫ ζ, v ζ) * w s) / exp (-2 * s)) atTop (𝓝 0) := by
    convert ((tendsto_gauss (A + 2) one_pos).const_mul Q).add ((tendsto_gauss (A + 2 + (1 + ℓ) / 3) (b := 3⁻¹) (by simp)).const_mul
      ((∫ ζ, v ζ) * perturbationRadius c ((M.D * B * ℓ + 1) * Q))) using 2 with s
    · simp only [r, w, perturbationRadius]
      rw [mul_rpow (by positivity) (exp_nonneg _), ← exp_mul, show (A + 2) * s - 1 * s ^ 2 = A * s + -s ^ 2 - -2 * s by ring,
        show (A + 2 + (1 + ℓ) / 3) * s - 3⁻¹ * s ^ 2 = A * s + ((1 + ℓ) * s - s ^ 2) * 3⁻¹ - -2 * s by ring]
      simp only [exp_sub, exp_add]; ring
    · simp
  have t' : Tendsto r atTop (𝓝 0) := by simpa using (tendsto_gauss 0 one_pos).const_mul Q
  refine ⟨Z', ‹_›, ⟨q.1, q.surjective, q.pos_map⟩, (A + 1) * 2, by simp, ?_⟩
  filter_upwards [((tendsto_pow_atTop A.succ_ne_zero).comp tendsto_natCast_atTop_atTop).eventually
    ((t.eventually_le_const one_pos).and (t'.eventually_le_const one_pos)), eventually_ge_atTop 1,
    (tendsto_pow_atTop (n := (A + 1) * 2) (by simp)).eventually ((eventually_cast_ge gauss4).and (eventually_log_ge A))]
    with n ⟨t, t'⟩ one ⟨four, lg⟩ ι C N W μ δ F G m le
  have := F.digits
  have cm := M.constantMarks (N := N) (n := m) c μ G.1
  have pw : n ^ A ≤ n ^ ((A + 1) * 2) := Nat.pow_le_pow_right one (by omega)
  refine ⟨⟨cm.1, cm.2, cm.3, fun i ζ => (cm.4 i ζ).mono four⟩, F.card.trans pw, ⟨F.price.1, F.price.2.trans (mod_cast pw)⟩,
    fun m n => (F.support _ m _ n).trans lg, ?_⟩
  have ns : (n : ℝ) ≤ n ^ (A + 1) := mod_cast Nat.le_self_pow (by simp) n
  simp only [Function.comp, Nat.succ_eq_add_one] at t t'
  rw [Nat.cast_pow, pow_mul]; generalize (n : ℝ) ^ (A + 1) = s at t t' ns
  have ps : 0 ≤ s := n.cast_nonneg.trans ns
  have pr : 0 < r s := by positivity
  have ws : 0 ≤ w s := wobble_nonneg c (by positivity)
  have nA : (n : ℝ) ^ A ≤ exp (A * s) := by rw [exp_nat_mul]; gcongr; linarith [add_one_le_exp s]
  obtain ⟨f, i, int, st⟩ := F.steady _ ⟨pr, t'⟩
  refine ⟨fun ζ => f ζ + v ζ * (exp (A * s) * w s), i.add (iv.mul_const _), ?_, fun i mem ζ u h => ?_⟩
  · rw [integral_add i (iv.mul_const _), integral_mul_const, sqrt_sq ps]; rw [div_le_one (exp_pos _)] at t; nlinarith
  have du j := (l j u).trans ((k u).trans (show _ ≤ r s by unfold r; gcongr; exact h))
  refine add_le_add (st i mem ζ u (du 0) (du 2)) ?_
  by_cases z : W.κ i ζ = 0
  · have := pv ζ; rw [z, zero_mul]; positivity
  rw [ov ζ (F.support i mem ζ z), one_mul]
  refine mul_le_mul ((W.κ_le mem ζ).trans (F.price.2.trans nA)) (d2_mark_le c (M.plain G.1 ..) (M.plain G.1 ..) fun x => ?_) (d2_nonneg ..) (exp_nonneg _)
  have a : dist (M.read m (μ i) (ζ * u) x) (M.read m (μ i) ζ x) ≤ M.D * (μ i * (B * r s)) * (exp (ℓ * s) * ℓ) := by
    refine (dist_coe_le ..).trans ?_
    rw [← sub_dotProduct, ← smul_sub]; refine (abs_dot_le ..).trans ?_
    rw [_root_.norm_smul, Real.norm_natCast]; gcongr
    · exact b ζ u _ (F.support i mem ζ z) (du 1) t'
    calc _ ≤ (ℓ : ℝ) ^ m := mod_cast norm_part_le M.D (-m) m x
      _ ≤ ℓ ^ n * ℓ := pow_succ (ℓ : ℝ) n ▸ pow_le_pow_right₀ (one_le_two.trans two_le_base) le
      _ ≤ exp ℓ ^ n * ℓ := by gcongr; linarith [add_one_le_exp ℓ]
      _ ≤ _ := by rw [← exp_nat_mul, mul_comm (n : ℝ)]; gcongr
  have sz : ℓ ^ N * μ i ≤ exp s := (F.size i mem).trans (exp_le_exp.2 ((mul_le_of_le_one_right n.cast_nonneg C.cast_inv_le_one).trans ns))
  have sh := G.le i mem ζ u (x ∘ .inr) _ pr (du 0)
  calc _ ≤ ℓ ^ N * (M.D * (μ i * (B * r s)) * (exp (ℓ * s) * ℓ)) + exp n * r s := by grw [_root_.dist_add_add_le, mul_add, a, sh]
    _ = ℓ ^ N * μ i * exp (ℓ * s) * (M.D * B * ℓ * r s) + exp n * 1 * r s := by ring
    _ ≤ exp s * exp (ℓ * s) * (M.D * B * ℓ * r s) + exp s * exp (ℓ * s) * r s := by gcongr; exact one_le_exp (by positivity)
    _ = _ := by simp only [r, sub_eq_add_neg, add_mul, one_mul, exp_add]; ring

end FiniteCoverTheory.Rigid
