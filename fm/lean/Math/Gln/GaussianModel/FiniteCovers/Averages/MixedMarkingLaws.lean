import Gln.GaussianModel.FiniteCovers.Averages.FineMixedMarkings

noncomputable section
namespace FiniteCoverTheory.Averages
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws Filter

variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) (v : L.Place) {a b c : ℝ}

theorem thick_mul (c h ξ ω) : D.thick (c * h) ξ ω = c * D.thick h ξ ω := by simp only [PrimeDivisors.thick, mul_assoc]

theorem thick_pos {p v} (h : 0 < a) (o : 0 < D.ord p v) (ξ) : 0 < D.thick a ξ (p, v) :=
  mul_pos (mul_pos (mul_pos h (Integers.log_prime_pos p)) (Real.exp_pos ξ)) o

theorem midRampPairing_smul (q : 0 < a) (p : 0 < c) (y y' z : L.SubspaceFlag) : midRampPairing v a (c • y) (c • y') z = c * midRampPairing v (c * a) y y' z := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_midRampPairing ..) ((tendsto_midRampPairing ..).const_mul c) ((eventually_gt_atTop 0).mono fun N n => ?_)
  simp only [unit_eq q, unit_eq (mul_pos p q), ramp_smul_eq_smul_ramp n q p, mid, ← Flag.smul_add _ _ p.le]
  simp [pair_smul_left, p.le, mul_left_comm c]

theorem rampDist_sub_le (q : 0 < a) (p : 0 < c) (l : c * a ≤ b) (x x' y y' : L.SubspaceFlag) : rampDist v a x x' - c * rampDist v b y y' ≤ d2 x (c • y) + d2 x' (c • y') := by
  grw [← rampDist_mono v y y' (mul_pos p q) l, ← rampDist_smul v y y' q p]
  linarith [rampDist_triangle v a x (c • y) x', rampDist_triangle v a (c • y) (c • y') x', rampDist_le_l2Dist v a x (c • y), rampDist_le_l2Dist v a (c • y') x', d2_comm x' (c • y')]

end FiniteCoverTheory.Averages

namespace GaussianFoundations.SlidingFunctions.Tower
open FiniteCoverTheory FiniteCoverTheory.Averages GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Filter Topology Real Set
open Integers (PrimePlace placesOver window)
open scoped BigOperators

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} (T : Tower D Z)

section Fixed
variable {ι : Type} (W : Loads Z ι) {m m' : ι → Z → L.SubspaceFlag} {B B' : ℝ}

theorem tendsto_burden (c : ∀ i ∈ W.index, ∀ᵐ ζ, ContinuousAt (W.κ i) ζ) :
    Tendsto (T.burden W) (comap Z.pos atTop) (𝓝 (∑ i ∈ W.index, ∫ ζ, W.κ i ζ)) := tendsto_finsetSum _ fun i a => T.tendsto_total (W.confined i) (c i a)

theorem tendsto_mean_weigh {f : ι → Z → ℝ} (h : ∀ i, BddReal (f i)) :
    Tendsto (fun ξ => ∫ z in unitBand Z ξ, |T.weigh W z f - ∑ i ∈ W.index, ∫ ζ, W.κ i ζ * f i ζ|) atTop (𝓝 0) := by
  have k (i) := (W.confined i).mul (h i)
  simpa only [Frobenius.weigh, Frobenius.total, integral_finsetSum _ fun i _ => (k i).integrable_volume, integral_finsetSum _ fun i _ => T.integrable_total (k i) _]
    using T.tendsto_mean_total (confined_sum (s := W.index) k)

theorem continuous_mixed (h : ∀ i, BddFlags (m i)) (c : ∀ i ∈ W.index, ∀ᵐ ζ, ContinuousAt (W.κ i) ζ ∧ ContinuousAt (fun ζ => Sq.mk (m i ζ)) ζ) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ z in comap Z.pos atTop, ∀ t z', dist z z' ≤ δ → d2 (T.mixed W m t z) (T.mixed W m t z') ≤ ε := by
  intro ε p
  obtain ⟨B, B₀, b⟩ := Frobenius.exists_norm_le W h
  obtain ⟨C, l⟩ := (T.bddReal_weigh W (fun i => (h i).norm) measurable_id').bounded
  have u : Tendsto (fun x : Z × Z => |Z.pos x.2|) (comap Z.pos atTop ×ˢ 𝓝 1) (𝓝 0) := (Z.continuous_pos.abs.tendsto' 1 0 (by simp)).comp tendsto_snd
  have t (i) (a : i ∈ W.index) : Tendsto (fun x : Z × Z => T.total (fun ζ => 2 * B * |W.κ i ζ - W.κ i (ζ * x.2)| +
      d2 (W.κ i ζ • m i ζ) (W.κ i (ζ * x.2) • m i (ζ * x.2))) x.1) (comap Z.pos atTop ×ˢ 𝓝 1) (𝓝 (∫ _ : Z, 0)) := by
    obtain ⟨ξ, s⟩ := (W.confined i).support
    have := (h i).1; have := W.price_pos
    refine T.tendsto_total_of_continuously (ξ := ξ + 1) (B := 4 * B * W.price) (tendsto_comap.comp tendsto_fst) (by fun_prop) (fun x ζ => ?_)
      ((u.eventually_le_const one_pos).mono fun x l ζ n => ?_) ((c i a).mono fun ζ ⟨c, d⟩ => ?_)
    · grw [abs_of_nonneg (add_nonneg (by positivity) (d2_nonneg ..)), d2_le_norm_add, Flag.norm_smul _ (W.nonneg ..), Flag.norm_smul _ (W.nonneg ..),
        abs_sub_le_of_nonneg_of_le (W.nonneg ..) (W.κ_le a _) (W.nonneg ..) (W.κ_le a _)]
      have k (ζ) := mul_le_mul (W.κ_le a ζ) (b i a ζ) (Flag.norm_nonneg _) this.le
      linarith [k ζ, k (ζ * x.2)]
    · by_contra o
      have := Z.pos_mul ζ x.2
      simp [of_not_not (mt (s ζ) (by linarith)), of_not_not (mt (s (ζ * x.2)) (by clear * - l o this; grind))] at n
    · have e : Tendsto (fun x : (Z × Z) × Z => x.2 * x.1.2) ((comap Z.pos atTop ×ˢ 𝓝 1) ×ˢ 𝓝 ζ) (𝓝 ζ) :=
        (tendsto_snd.mul (tendsto_snd.comp tendsto_fst)).mono_right (by rw [mul_one])
      have k := (((c.tendsto.comp tendsto_snd).sub (c.tendsto.comp e)).abs.const_mul (3 * B)).add
        ((c.tendsto.comp e).mul ((d.tendsto.comp tendsto_snd).dist (d.tendsto.comp e)))
      refine squeeze_zero (fun _ => add_nonneg (by positivity) (d2_nonneg ..)) (fun x => ?_) (k.mono_right (by simp))
      grw [d2_triangle _ (W.κ i (x.2 * x.1.2) • m i x.2), d2_smul_smul _ (W.nonneg ..) (W.nonneg ..), d2_smul _ _ (W.nonneg ..), b i a]; dsimp; linarith
  obtain ⟨P, e, Q, q, k⟩ := eventually_prod_iff.1 (((tendsto_finsetSum _ t).add ((u.const_mul 2).mul_const C)).eventually_le_const (u := ε) (by simpa))
  obtain ⟨δ, d, q⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 q
  refine ⟨δ, d, e.mono fun z e t z' n => le_trans ?_ (k e (@q (z * z'⁻¹) (by simpa using (dist_mul_right z z' z'⁻¹).trans_le n)))⟩
  refine (d2_triangle ..).trans (add_le_add (T.d2_mixed_move W h t z b _) ?_)
  grw [show (z * z'⁻¹)⁻¹ * z = z' by simp, T.d2_mixed_unit W h, le_of_abs_le (l z')]; simp [← sub_eq_add_neg, abs_sub_comm]

private theorem to_limit (h : ∀ i, BddFlags (m i)) {a c ε t ξ : ℝ} (k : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.mixed W m 0 z‖ ^ 2) atTop (𝓝 c))
    (e : ∀ᶠ ξ in atTop, ∫ z in unitBand Z ξ, |‖T.mixed W m 0 z‖ ^ 2 - a| ≤ ε) (l : ∫ z in unitBand Z ξ, |‖T.mixed W m t z‖ ^ 2 - a| ≤ ε) :
    ∫ z in unitBand Z ξ, |‖T.mixed W m t z‖ ^ 2 - c| ≤ 2 * ε := by
  have b (t) := (T.bddFlags_mixed W h (measurable_const (a := t)) measurable_id').norm.pow 2
  have := le_of_tendsto (k.sub_const a).abs (e.mono fun ξ => (abs_mean_sub_le (b 0) a).trans)
  refine (mean_le_of (Ω := Unit) (δ := ε) (fun _ => ((b t).sub (.const a)).abs) (fun _ => l) zero_le_one (by simp) (.of_forall fun z => ?_)).trans (by linarith)
  rw [Fintype.expect_const]; linarith [abs_sub_le (‖T.mixed W m t z‖ ^ 2) a c, abs_sub_comm a c]

private theorem norm_law {Ω : Type} [Fintype Ω] [Nonempty Ω] {M : Ω → Z → L.SubspaceFlag} {a : Ω → ℝ} {J ξ₀ ξ t ε δ : ℝ} (w : W.Within J ξ₀ m) (P : ∀ c, W.Picks m (M c))
    (l : ∀ c, ∫ z in unitBand Z ξ, |‖T.avg (M c) t z‖ ^ 2 - a c| ≤ ε) (k : ∀ z, ξ ≤ Z.pos z → 𝔼 c, d2 (T.mixed W m t z) (W.price • T.avg (M c) t z) ≤ δ) :
    ∫ z in unitBand Z ξ, |‖T.mixed W m t z‖ ^ 2 - 𝔼 c, W.price ^ 2 * a c| ≤ 24 * J ^ 3 * δ + W.price ^ 2 * ε :=
  mean_law (fun c => (T.bddFlags_avg ((P c).marked w) measurable_const measurable_id').norm.pow 2) l (sq_nonneg _) <|
    (ae_restrict_mem (band_measurableSet ..)).mono fun z b => (Finset.expect_le_expect fun c _ => abs_sq_sub_le T.1 (P c) w t z).trans <| by
      have := w.one; grw [← Finset.mul_expect, k z b.1]

private theorem nearly_limit [Values T] (h : ConstantMarks B m) {ε : ℝ} (p : 0 < ε) :
    ∃ a, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.mixed W m t z‖ ^ 2 - a| ≤ ε := by
  obtain ⟨J, w⟩ := W.exists_within h
  obtain ⟨C, o⟩ := exists_ordinary T.1
  have := W.price_pos
  obtain ⟨n, n₀, small⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat (31 * J ^ 4 : ℝ)).const_mul (24 * J ^ 3 : ℝ)).eventually_le_const
    (u := ε / 2) (by simpa))).exists
  obtain ⟨Ω, _, _, M, P, -, near⟩ := o (Z' := Z) ⟨.id Z, Function.surjective_id, fun _ => rfl⟩ w n₀ le_rfl le_rfl (integrable_zero ..) (by simp) (by simp +contextual)
  choose a l using fun c => Values.limit (T := T) ((P c).isMarking h w.support)
  have far : Tendsto (fun ξ : ℝ => C * exp (-(ξ - J) / 4)) atTop (𝓝 (C * 0)) :=
    (tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).atBot_div_const four_pos)).const_mul C
  refine ⟨𝔼 c, W.price ^ 2 * a c, ?_⟩
  filter_upwards [eventually_all.2 fun c => l c (ε / 2 / W.price ^ 2) (by positivity),
    eventually_forall_ge_atTop.2 (far.eventually_le_const (u := ((n : ℝ) ^ 2)⁻¹) (by rw [mul_zero]; positivity))] with ξ l far t
  grw [norm_law T W w P (l · t) fun z b => near t z (far _ b), small, mul_div_cancel₀ _ (by positivity), add_halves]

private theorem tendsto_zero_unit [Values T] (h : ConstantMarks B m) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.mixed W m 0 z‖ ^ 2) atTop (𝓝 (T.remoteBandCoherence W m)) :=
  tendsto_nhds_limUnder <| RampLaws.exists_limit fun _ p => (nearly_limit T W h (half_pos p)).imp fun a l => l.mono fun _ l =>
    ((abs_mean_sub_le ((T.bddFlags_mixed W h.bddFlags measurable_const measurable_id').norm.pow 2) a).trans (l 0)).trans_lt (half_lt_self p)

variable [Values T] (h : ConstantMarks B m)
include h

theorem mean_remoteBandCoherence : ∀ ε > 0, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.mixed W m t z‖ ^ 2 - T.remoteBandCoherence W m| ≤ ε := fun ε p =>
  (nearly_limit T W h (half_pos p)).elim fun _ e => e.mono fun _ l t => (to_limit T W h.bddFlags (tendsto_zero_unit T W h) (e.mono fun _ l => l 0) (l t)).trans (by linarith)

theorem tendsto_mean_remoteBandCoherence (t : ℝ → ℝ) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, |‖T.mixed W m (t ξ) z‖ ^ 2 - T.remoteBandCoherence W m|) atTop (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (T.mean_remoteBandCoherence W h ε p).mono fun ξ l => by
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity)]; exact l _

theorem tendsto_remoteBandCoherence (t : ℝ → ℝ) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.mixed W m (t ξ) z‖ ^ 2) atTop (𝓝 (T.remoteBandCoherence W m)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (by simp)
    (fun _ => abs_mean_sub_le ((T.bddFlags_mixed W h.bddFlags measurable_const measurable_id').norm.pow 2) _) (T.tendsto_mean_remoteBandCoherence W h t)

theorem near_remoteBandCoherence (c : ∀ i ∈ W.index, ∀ᵐ ζ, ContinuousAt (W.κ i) ζ ∧ ContinuousAt (fun ζ => Sq.mk (m i ζ)) ζ) :
    ∀ ε > 0, ∀ᶠ z in comap Z.pos atTop, ∀ t, |‖T.mixed W m t z‖ ^ 2 - T.remoteBandCoherence W m| ≤ ε := by
  intro ε p
  have b := T.bddFlags_mixed W h.bddFlags measurable_fst measurable_snd
  obtain ⟨C, l⟩ := b.bounded
  obtain ⟨η, o, small⟩ := exists_pos_mul_lt (half_pos p) (C + C)
  obtain ⟨δ, d, e⟩ := T.continuous_mixed W h.bddFlags c η o
  let U := Metric.ball (1 : Z) (min δ 2⁻¹)
  have v : 0 < volume.real U := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by positivity)).ne' measure_ball_ne_top
  filter_upwards [e, (tendsto_atTop_add_const_right _ (-2⁻¹) tendsto_comap).eventually (T.mean_remoteBandCoherence W h _ (mul_pos (half_pos p) v))] with z e k t
  have f : BddReal fun z => |‖T.mixed W m t z‖ ^ 2 - T.remoteBandCoherence W m| := (((b.comp (measurable_prodMk_left (x := t))).norm.pow 2).sub (.const _)).abs
  have s : Metric.ball z (min δ 2⁻¹) ⊆ unitBand Z (Z.pos z + -2⁻¹) := fun x n => by
    have := abs_lt.1 ((Z.abs_pos_sub_le x z).trans_lt (n.trans_le (min_le_right ..))); constructor <;> linarith
  have i := f.integrable (μ := volume.restrict (unitBand Z (Z.pos z + -2⁻¹)))
  have a := (setIntegral_ge_of_const_le_real (c := |‖T.mixed W m t z‖ ^ 2 - T.remoteBandCoherence W m| - ε / 2) measurableSet_ball measure_ball_ne_top (fun x n => ?_)
    (IntegrableOn.mono_set i s)).trans ((setIntegral_mono_set i (.of_forall (by simp)) s.eventuallyLE).trans (k t))
  · rw [show volume.real (Metric.ball z (min δ 2⁻¹)) = volume.real U from congrArg ENNReal.toReal (by rw [← measure_preimage_mul _ z]; simp [U])] at a
    linarith [le_of_mul_le_mul_right a v]
  have : |‖T.mixed W m t z‖ ^ 2 - ‖T.mixed W m t x‖ ^ 2| ≤ (C + C) * η := by
    have u := add_nonneg (T.mixed W m t z).norm_nonneg (T.mixed W m t x).norm_nonneg
    have u' := add_le_add (l (t, z)) (l (t, x))
    rw [sq_sub_sq, abs_mul, abs_of_nonneg u]
    exact mul_le_mul u' (le_trans (by simpa using abs_dist_sub_le (Sq.mk (T.mixed W m t z)) ⟨T.mixed W m t x⟩ ⟨0⟩)
      (e t x ((Metric.mem_ball'.1 n).le.trans (min_le_left ..)))) (by simp) (u.trans u')
  linarith [abs_sub_le (‖T.mixed W m t z‖ ^ 2) (‖T.mixed W m t x‖ ^ 2) (T.remoteBandCoherence W m)]

theorem remoteBandCoherence_nonneg : 0 ≤ T.remoteBandCoherence W m := ge_of_tendsto' (T.tendsto_remoteBandCoherence W h 0) fun _ => by positivity

theorem remoteBandCoherence_translate (u : Z) : T.remoteBandCoherence (W.translate u) (fun i ζ => m i (ζ * u)) = T.remoteBandCoherence W m := by
  refine (((T.tendsto_remoteBandCoherence W h fun _ => 0 - Z.pos u).comp (tendsto_atTop_add_const_left _ (-Z.pos u) tendsto_id)).congr fun ξ => ?_).limUnder_eq
  simp only [Frobenius.mixed_translate, Function.comp]
  rw [← (measurePreserving_mul_left volume u⁻¹).setIntegral_preimage_emb (measurableEmbedding_mulLeft _)]
  congr 2; ext; simp [unitBand, add_assoc]

theorem remoteBandCoherence_aut (τ : Aut L) : T.remoteBandCoherence W (fun i ζ => τ • m i ζ) = T.remoteBandCoherence W m := by
  simp [Frobenius.remoteBandCoherence, T.mixed_aut W h.bddFlags]

theorem exists_typical {ι' : Type} {W' : Loads Z ι'} {m' : ι' → Z → L.SubspaceFlag} (h' : ConstantMarks B' m') {f : ι → Z → ℝ} (k : ∀ i, BddReal (f i)) :
    ∃ z : ℝ → Z, Tendsto z atTop (comap Z.pos atTop) ∧ Tendsto (fun ξ => ‖T.mixed W m 0 (z ξ)‖) atTop (𝓝 √(T.remoteBandCoherence W m)) ∧
      Tendsto (fun ξ => ‖T.mixed W' m' 0 (z ξ)‖) atTop (𝓝 √(T.remoteBandCoherence W' m')) ∧
      Tendsto (fun ξ => T.weigh W (z ξ) f) atTop (𝓝 (∑ i ∈ W.index, ∫ ζ, W.κ i ζ * f i ζ)) := by
  have a := (((T.bddFlags_mixed W h.bddFlags (measurable_const (a := 0)) measurable_id').norm.pow 2).sub (.const (T.remoteBandCoherence W m))).abs
  have b := (((T.bddFlags_mixed W' h'.bddFlags (measurable_const (a := 0)) measurable_id').norm.pow 2).sub (.const (T.remoteBandCoherence W' m'))).abs
  have c := ((T.bddReal_weigh W k measurable_id').sub (.const (∑ i ∈ W.index, ∫ ζ, W.κ i ζ * f i ζ))).abs
  have t := ((T.tendsto_mean_remoteBandCoherence W h fun _ => 0).add (T.tendsto_mean_remoteBandCoherence W' h' fun _ => 0)).add (T.tendsto_mean_weigh W k)
  simp only [← integral_add a.integrable b.integrable, ← integral_add (a.add b).integrable c.integrable, add_zero] at t
  choose z i l using fun ξ => exists_notMem_null_le_integral (μ := volume.restrict (unitBand Z ξ)) ((a.add b).add c).integrable (ae_restrict_mem (band_measurableSet ..))
  have s {g : ℝ → ℝ} {x} (n : ∀ ξ, |g ξ - x| ≤ _) : Tendsto g atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun ξ => (n ξ).trans (l ξ)) t)
  have o (x y z : ℝ) : |x| ≤ |x| + |y| + |z| ∧ |y| ≤ |x| + |y| + |z| ∧ |z| ≤ |x| + |y| + |z| := by clear * -; grind
  exact ⟨z, tendsto_comap_iff.2 (tendsto_atTop_mono (fun ξ => (of_not_not (i ξ)).1) tendsto_id), (s fun _ => (o ..).1).sqrt.congr (by simp),
    (s fun _ => (o ..).2.1).sqrt.congr (by simp), s fun _ => (o ..).2.2⟩

theorem sqrt_remoteBandCoherence_le_of {ι' : Type} {W' : Loads Z ι'} {m' : ι' → Z → L.SubspaceFlag} (h' : ConstantMarks B' m') {f : ι → Z → ℝ} (k : ∀ i, BddReal (f i))
    (l : ∀ᶠ z in comap Z.pos atTop, ‖T.mixed W m 0 z‖ ≤ ‖T.mixed W' m' 0 z‖ + T.weigh W z f) :
    √(T.remoteBandCoherence W m) ≤ √(T.remoteBandCoherence W' m') + ∑ i ∈ W.index, ∫ ζ, W.κ i ζ * f i ζ :=
  let ⟨_, t, a, b, c⟩ := T.exists_typical W h (W' := W') h' k
  le_of_tendsto_of_tendsto a (b.add c) (t.eventually l)

theorem sqrt_remoteBandCoherence_le (h' : ConstantMarks B' m') :
    √(T.remoteBandCoherence W m) ≤ √(T.remoteBandCoherence W m') + ∑ i ∈ W.index, ∫ ζ, W.κ i ζ * d2 (m i ζ) (m' i ζ) :=
  T.sqrt_remoteBandCoherence_le_of W h h' (fun i => (h.bddFlags i).d2 (h'.bddFlags i)) <| .of_forall fun z => by
    grw [← T.d2_mixed_le W h.bddFlags 0 z h'.bddFlags, add_comm]; simpa using d2_triangle (T.mixed W m 0 z) (T.mixed W m' 0 z) 0

theorem le_sqrt_remoteBandCoherence {x : L.SubspaceFlag} (n : x.In (Neutral ·)) : ∑ i ∈ W.index, ∫ ζ, W.κ i ζ * pair (m i ζ) x ≤ √(T.remoteBandCoherence W m) * ‖x‖ :=
  let ⟨_, _, a, _, c⟩ := T.exists_typical W h (W' := W) h fun i => (h.bddFlags i).pair (.const x)
  le_of_tendsto_of_tendsto' c (a.mul_const _) fun _ => (T.le_pair_mixed W h.bddFlags 0 _ n).trans (le_of_abs_le (abs_pair_le ..))

end Fixed

variable [Values T] [LieValues T] [Linear Z'] (q : Onto Z Z') (A : ℕ)

theorem mixed_norm : ∀ᶠ j : ℕ in atTop, ∀ (ι : Type) (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag), W.Fine q j m → ∀ t, ∀ ξ ≥ log j ^ 2,
    ∫ z in unitBand Z ξ, |‖T.mixed W m t z‖ ^ 2 - T.remoteBandCoherence W m| ≤ ((j : ℝ) ^ A)⁻¹ := by
  obtain ⟨δ, d, near⟩ := T.exists_choices q
  obtain ⟨ε, e, law⟩ := LieValues.norm (T := T) q
  filter_upwards [near, law, eventually_cast_ge 2, (show Tiny fun j => 2 * (24 * j ^ 3 * δ j + j ^ 2 * |ε j|) by tiny) A] with j near law big small ι W m f t ξ far
  obtain ⟨Ω, _, _, M, P, F, near⟩ := near.2 ι W m f
  choose a law using fun c => law _ (F c)
  have k (t ξ far) := norm_law T W (f.within big) P (law · t ξ far) fun z b => near t z (by linarith [sq_nonneg (log j)])
  have := W.price_pos
  grw [to_limit T W f.bddFlags (tendsto_zero_unit T W f.1) (eventually_atTop.2 ⟨_, k 0⟩) (k t ξ far), le_abs_self (ε j), f.price.2, le_of_abs_le small]

omit [Values T]

theorem mixed_pairing : ∀ᶠ j : ℕ in atTop, ∀ (ι : Type) (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag), W.Fine q j m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) →
    y.mean = 0 → y.MomentLE j → ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.mixed W m t z) y - a| ≤ ((j : ℝ) ^ A)⁻¹ := by
  obtain ⟨δ, d, near⟩ := T.exists_choices q
  obtain ⟨ε, e, law⟩ := LieValues.pairing (T := T) q
  filter_upwards [near, law, (show Tiny fun j => δ j * √(max (j : ℝ) 0 + 1) + j * |ε j| by tiny) A] with j near law small ι W m f t y n o b
  obtain ⟨Ω, _, _, M, -, F, near⟩ := near.2 ι W m f
  choose a law using fun c => law _ (F c) t y n o b
  have p := W.price_pos
  refine ⟨_, fun ξ far => (mean_law (δ := δ j * √(max (j : ℝ) 0 + 1)) (fun c => (T.bddFlags_avg (F c).marked measurable_const measurable_id').pair (.const y))
    (law · ξ far) p.le ((ae_restrict_mem (band_measurableSet ..)).mono fun z i => ?_)).trans (by grw [le_abs_self (ε j), f.price.2, le_of_abs_le small])⟩
  grw [← near t z (by linarith [sq_nonneg (log j), i.1]), Finset.expect_mul]
  exact Finset.expect_le_expect fun c _ => pair_smul_left _ y p.le ▸ (abs_pair_sub_le ..).trans
    (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (Averages.sq_norm_le b)) (d2_nonneg ..))

theorem mixed_midpoint : ∀ᶠ j : ℕ in atTop, ∀ (ι : Type) (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag), W.Fine q j m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) →
    y.mean = 0 → y.MomentLE j → ∀ h, W.price * h ∈ Icc (j : ℝ)⁻¹ j → ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.mixed W m t z) (T.mixed W m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ((j : ℝ) ^ A)⁻¹ := by
  obtain ⟨δ, d, near⟩ := T.exists_choices q
  obtain ⟨ε, e, law⟩ := LieValues.midpoint (T := T) q
  filter_upwards [near, law, (show Tiny fun j => 4 * (δ j * √(max (j : ℝ) 0 + 1)) + j * |ε j| by tiny) A] with j ⟨δ₀, near⟩ law small ι W m f t y n o b h k
  obtain ⟨Ω, _, _, M, -, F, near⟩ := near ι W m f
  choose a law using fun c => law _ (F c) t y n o b _ k
  have p := W.price_pos
  have h₀ : 0 < h := pos_of_mul_pos_right ((inv_pos.2 (p.trans_le f.price.2)).trans_le k.1) p.le
  have B := f.bddFlags
  refine ⟨_, fun ξ far P far' => (mean_law (δ := 4 * (δ j * √(max (j : ℝ) 0 + 1))) (fun c => by have := (F c).marked; fun_prop)
    (law · ξ far P far') p.le ((ae_restrict_mem (band_measurableSet ..)).mono fun z i => ?_)).trans (by grw [le_abs_self (ε j), f.price.2, le_of_abs_le small])⟩
  let E (c z) := d2 (T.mixed W m t z) (W.price • T.avg (M c) t z)
  have I (c) : BddReal fun ω => (E c z + E c (z * T.θ ω)) / 2 * ‖y‖ := by have := (F c).marked; fun_prop
  have u : log j ^ 2 / 2 ≤ Z.pos z := by linarith [sq_nonneg (log j), i.1]
  refine (Finset.expect_le_expect fun c _ => ?_).trans ((expect_integral_le (μ := window D 1 P) I (.of_forall fun ω => ?_)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using window_one_le D P)) (by positivity)))
  · have := (F c).marked
    rw [← integral_const_mul, ← integral_sub (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (I c).integrable (Marks.ae_window fun r _ => (ae_ord_pos D r).mono fun v o => ?_)
    rw [thick_mul, ← midRampPairing_smul v (thick_pos D h₀ o _) p]
    exact (abs_midRampPairing_sub_left ..).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add (rampDist_le_l2Dist ..) (rampDist_le_l2Dist ..)) two_pos.le) y.norm_nonneg)
  · rw [← Finset.expect_mul, ← Finset.expect_div, Finset.expect_add_distrib]
    exact mul_le_mul (by linarith [near t z u, near t (z * T.θ ω) (by simp only [Z.pos_mul, T.pos_θ]; linarith [Integers.log_prime_pos ω.1])])
      (le_sqrt_of_sq_le (Averages.sq_norm_le b)) (by simp) δ₀.le

theorem mixed_thin : ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∀ (ι : Type) (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag), W.Fine q j m → ∀ t, ∀ ξ ≥ log j ^ 2,
    ∀ p : Nat.Primes, (∀ u ∈ T.inertia p, q u = 1) → ∀ k : ℕ, ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick ((j : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v))
      (T.mixed W m t z) (T.mixed W m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ ((j : ℝ) ^ A)⁻¹ := by
  obtain ⟨δ, d, near⟩ := T.exists_choices q
  obtain ⟨C, law⟩ := LieValues.thin (T := T) q (A + 2)
  use C + 1
  filter_upwards [near, law, d (A + 2), eventually_cast_ge 2] with j near law small big ι W m f t ξ far r good k
  obtain ⟨Ω, _, _, M, -, F, near⟩ := near.2 ι W m f
  have p := W.price_pos
  have B := f.bddFlags
  refine (mean_le_of (δ := δ j + δ j) (fun c => by have := (F c).marked; fun_prop) (fun c => law _ (F c) t ξ far r good k) p.le
    (fun _ => integral_nonneg fun _ => rampDist_nonneg ..) ((ae_restrict_mem (band_measurableSet ..)).mono fun z i => ?_)).trans
      (by grw [le_of_abs_le small, f.price.2, pow_add]; field_simp; nlinarith only [big])
  let E (c z) := d2 (T.mixed W m t z) (W.price • T.avg (M c) t z)
  have I (c) : BddReal fun v => E c z + E c (z * T.θ (r, v) ^ k) := by have := (F c).marked; fun_prop
  have u : log j ^ 2 / 2 ≤ Z.pos z := by linarith [sq_nonneg (log j), i.1]
  refine (Finset.expect_le_expect fun c _ => ?_).trans ((expect_integral_le (μ := placesOver D r) (δ := δ j + δ j) I (.of_forall fun v => ?_)).trans (by simp))
  · have := (F c).marked
    rw [← integral_const_mul, ← integral_sub (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop))]
    refine integral_mono_ae (BddReal.integrable (by fun_prop)) (I c).integrable ((ae_ord_pos D r).mono fun v o => ?_)
    refine rampDist_sub_le v (thick_pos D (by positivity) o _) p ?_ ..
    rw [← thick_mul]; unfold PrimeDivisors.thick
    grw [f.price.2]; exact le_of_eq (by field_simp; ring)
  · rw [Finset.expect_add_distrib]
    exact add_le_add (near t z u) (near t _ (u.trans (by simp [T.pos_θ]; positivity)))

end GaussianFoundations.SlidingFunctions.Tower
