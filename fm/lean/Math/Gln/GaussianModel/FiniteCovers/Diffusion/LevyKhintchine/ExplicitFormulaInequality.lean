import Gln.GaussianModel.FiniteCovers.Diffusion.LevyKhintchine.QuadraticForm
import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Seminorm

noncomputable section
namespace FiniteCoverTheory.Diffusion.Levy
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set Filter Topology Metric Function
open GaussianFoundations.Zeros.Formula (bdd)
open Converges (of_fin of_test)
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {A B : Z → ℝ} {d e : ℝ}

structure Value (𝓔 : Energy Z) (S : Spectrum Z) (A : Z → ℝ) (d : ℝ) : Prop where
  converges : Converges S A
  continuous : Continuous A
  tendsto : Tendsto (fun β => weil S (conv β A)) (shrink 𝓔) (𝓝 d)

theorem eventually_tame : ∀ᶠ β in shrink 𝓔, 𝓔.Tame β := mem_inf_of_right fun _ => And.left

open scoped Matrix.Norms.Frobenius in
theorem exists_bound_conv (S : Spectrum Z) (a : A ∈ flowTestFunctions Z) :
    ∃ b, Summable b ∧ ∀ (β : {β : Z → ℝ // IsPeak β}) π, ‖S.terms (fun χ t => (trace χ t (conv β A)).re) π‖ ≤ b π := by
  have b := flowTestFunctions.isBdd a
  refine S.exists_summable_bound ⟨(flowTestFunctions.finite a).imp fun F h σ i n β t => ?_, fun σ => ?_⟩
  · simp [σ.trace_eq t (β.2.bdd.conv b), σ.hat_conv _ β.2.bdd b, h σ i n]
  obtain ⟨C, h⟩ := flowTestFunctions.hat_decay a σ 1
  refine ⟨C * ‖(1 : Matrix σ.ι σ.ι ℂ)‖, fun β t => ?_⟩
  grw [Complex.abs_re_le_norm, σ.trace_eq t (β.2.bdd.conv b), ← mul_one (σ.hat _ _), norm_trace_mul_le, σ.hat_conv _ β.2.bdd b,
    σ.norm_hat_mul_le t β.2.bdd, β.2.one, ← h t]
  simp [mul_assoc]

theorem Value.of_test (a : A ∈ flowTestFunctions Z) : Value 𝓔 S A (weil S A) := by
  have b := flowTestFunctions.isBdd a
  obtain ⟨c, s, l⟩ := exists_bound_conv S a
  have t : Tendsto (fun β => S.τ (conv β A)) (peak Z) (𝓝 (S.τ A)) := by
    refine (tendsto_tsum_of_dominated_convergence s (fun π => ?_) (eventually_peak.mono fun β h => l ⟨β, h⟩)).div_const 2
    by_cases e : S.m π.1 π.2 = 0
    · simp [Spectrum.terms, e, tendsto_const_nhds]
    obtain ⟨σ, -, e⟩ := S.irr e
    refine .const_mul _ ?_
    simp only [← e, σ.trace_eq _ b]
    exact (((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto _).comp (tendsto_hat σ _ b)).congr'
      (eventually_peak.mono fun β h => congrArg Complex.re (σ.trace_eq _ (h.bdd.conv b)).symm)
  refine ⟨.of_test a, flowTestFunctions.continuous a, .mono_left ?_ (shrink_le 𝓔)⟩
  have := ((tendsto_mass.mul_const (mass A)).add (tendsto_comass.mul_const (comass A))).sub (t.const_mul 2)
  rw [one_mul, one_mul] at this
  exact this.congr' (eventually_peak.mono fun β h => by simp [weil, mass_conv h.bdd b, comass_conv h.bdd b])

variable (g : S.Gives 𝓔)
include g

theorem Value.add (a : Value 𝓔 S A d) (b : Value 𝓔 S B e) : Value 𝓔 S (A + B) (d + e) :=
  ⟨a.1.add b.1, a.2.add b.2, (a.3.add b.3).congr' (eventually_tame.mono fun _ t => ((of_fin g t.1).weil_add a.1 b.1).symm)⟩

theorem Value.sub (a : Value 𝓔 S A d) (b : Value 𝓔 S B e) : Value 𝓔 S (A - B) (d - e) :=
  a.add (B := -B) g ⟨b.1.neg, b.2.neg, by simpa using b.3.neg⟩

theorem Value.nonneg (a : Value 𝓔 S A d) (p : 0 ≤ A) (o : A 1 = 0) : 0 ≤ d := by
  refine le_of_forall_gt_imp_ge_of_dense fun e lt => ?_
  obtain ⟨δ, q, h⟩ := (hasBasis_shrink 𝓔).eventually_iff.1 ((a.3.eventually_le_const lt).and (shrink_le 𝓔
    (eventually_peak.and ((tendsto_mass.eventually_le_const one_lt_two).and (tendsto_comass.eventually_le_const one_lt_two)))))
  obtain ⟨F, f, one, -, s⟩ := 𝓔.exists_peak 1 q
  obtain ⟨Θ, m, -, near⟩ := flowTestFunctions.dense (A := -F) f.2.neg f.compact.neg isOpen_univ (subset_univ _) one_half_pos
  obtain ⟨c, sum, l⟩ := exists_bound_conv S (neg_mem m)
  refine (Formula.le_of_small (f := fun ε => e + ε * (2 * (|mass (-Θ)| + |comass (-Θ)| + mass F + comass F) + ∑' π, c π)) (by fun_prop)
    fun ε r => ?_).trans_eq (by simp)
  let X := ε • -Θ - A
  have θ : Converges S (-Θ) := .of_test (neg_mem m)
  have x : Converges S X := (θ.smul ε).sub a.1
  have k : Continuous X := ((flowTestFunctions.continuous m).neg.const_smul ε).sub a.2
  have u := x.posPart g k
  have v : 𝓔.Tame X⁻ := x.neg.posPart g k.neg
  have le : X⁺ ≤ ε • F := sup_le (fun z => by
    have := (near z).1; have := p z
    simp_all only [X, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]; nlinarith [(near z).1]) (f.smul r.le).nonneg
  have pos := Formula.halfMass_pos u.transpose.2 u.transpose.compact (z := 1) (by
    have : Θ 1 ≤ -F 1 + 1 / 2 := (near 1).2
    simp [transpose, X, o]; nlinarith)
  set β := (halfMass (transpose X⁺))⁻¹ • transpose X⁺ with def_β
  have t : 𝓔.Tame β := u.transpose.smul (by positivity)
  obtain ⟨w, pk, μ, ν⟩ := h (x := β) ⟨fun z n => by
    have := s z⁻¹ (right_ne_zero_of_mul (((u.nonneg _).lt_of_ne' (right_ne_zero_of_mul (right_ne_zero_of_mul n))).trans_le (le _)).ne')
    rwa [← inv_one, dist_inv_inv] at this, t, by rw [halfMass_smul (by positivity), inv_mul_cancel₀ pos.ne']⟩
  have b := of_fin g t.1
  have h1 : 0 ≤ weil S (conv β X⁻) := by
    rw [smul_conv, weil_smul]; exact mul_nonneg (by positivity) (weil_nonneg g u.1 v.1 (posPart_inf_negPart_eq_zero X))
  have h2 := congrArg (weil S <| conv β ·) (sub_eq_sub_iff_add_eq_add.1 (posPart_sub_negPart X))
  simp only [b.weil_add (of_fin g u.1) a.1, b.weil_add (θ.smul ε) (of_fin g v.1), conv_smul, weil_smul, b.weil_conv θ] at h2
  have h3 : 0 ≤ S.τ (conv β X⁺) := by rw [smul_conv, τ_smul]; exact mul_nonneg (by positivity) (of_fin g u.1).nonneg
  have h4 := hasSum_le (fun π => (le_abs_self _).trans (l ⟨β, pk⟩ π)) (b.hasSum_conv θ) sum.hasSum
  have h5 := mul_le_mul μ (mass_mono (bdd u) ((bdd f).smul ε) le) (mass_nonneg u.nonneg) zero_le_two
  have h6 := mul_le_mul ν (comass_mono (bdd u) ((bdd f).smul ε) le) (comass_nonneg u.nonneg) zero_le_two
  have h7 {x : ℝ} (y) (p : 0 ≤ x) (l : x ≤ 2) : -(2 * |y|) ≤ x * y := neg_le_of_abs_le (by grw [abs_mul, abs_of_nonneg p, l])
  rw [b.weil_conv (of_fin g u.1)] at h2
  rw [mass_smul F] at h5
  rw [comass_smul F] at h6
  linear_combination w + h1 - h2 + 2 * h3 + h5 + h6 +
    ε * (h4 + h7 (mass (-Θ)) (mass_nonneg t.nonneg) μ + h7 (comass (-Θ)) (comass_nonneg t.nonneg) ν)

variable (k : 𝓔.Crosses κ)
include k

open scoped Pointwise in
theorem Value.of_far (a : 𝓔.Tame A) (n : 1 ∉ tsupport A) : Integrable A κ ∧ Value 𝓔 S A (∫ z, A z ∂κ) := by
  obtain ⟨c, l⟩ := (bdd a).bdd
  obtain ⟨δ, p, s⟩ := nhds_basis_closedBall.mem_iff.1 ((isClosed_tsupport A).compl_mem_nhds n)
  replace s {z} (m : z ∈ closedBall 1 δ) : z⁻¹ ∉ tsupport A := s (by rwa [mem_closedBall, ← inv_one, dist_inv_inv])
  have K := (isCompact_closedBall (1 : Z) δ).mul a.compact
  have f := k.finite K fun ⟨x, m, y, n, e⟩ => s m (by rwa [inv_eq_of_mul_eq_one_right e])
  have ev : ∀ᶠ β in shrink 𝓔, _ := (hasBasis_shrink 𝓔).mem_of_mem p
  refine ⟨(integrableOn_iff_integrable_of_support_subset (subset_tsupport A)).1
    (Measure.integrableOn_of_bounded (k.finite a.compact n).ne a.2.aestronglyMeasurable (.of_forall l)), of_fin g a.1, a.2,
    .congr' (f₁ := fun β => ∫ z, conv β A z ∂κ) (ev.mono fun β ⟨u, t, _⟩ => ?_) ?_⟩
  · have h := weil_eq_len g t.transpose.1 a.1
    rw [transpose_transpose, k.len .zero t.transpose a (disjoint_left.2 fun z m => by
      rw [tsupport_transpose] at m; simpa using s (closure_ball_subset_closedBall (closure_mono u m)))] at h
    refine .trans (congrArg _ (funext fun z => ?_)) h.symm
    rw [conv_apply', ← integral_inv_eq_self]; simp [transpose, (Z.exp_pos _).ne']
  refine tendsto_integral_filter_of_dominated_convergence _ (eventually_tame.mono fun β t => (continuous_conv (bdd t) (bdd a)).aestronglyMeasurable)
    ?_ ((integrableOn_const (C := 2 * c) f.ne).integrable_indicator K.measurableSet) (.of_forall fun z => ?_)
  · filter_upwards [ev, shrink_le 𝓔 (tendsto_mass.eventually_le_const one_lt_two)] with β ⟨u, t, _⟩ μ
    refine .of_forall fun z => le_indicator_apply (fun _ => (abs_conv_le t.integrable l z).trans ?_) fun m => ?_
    · simp only [abs_of_nonneg (t.nonneg _)]; exact mul_le_mul_of_nonneg_right μ ((abs_nonneg _).trans (l 1))
    · exact norm_le_zero_iff.2 (by_contra fun n => m (mul_subset_mul (u.trans ball_subset_closedBall) (subset_tsupport A) (support_conv β A n)))
  · have := a.2
    simpa [conv_apply'] using (tendsto_peak (f := fun y => A (y⁻¹ * z)) (by fun_prop)).mono_left (shrink_le 𝓔)

theorem Value.integral_le (a : Value 𝓔 S A d) (p : 0 ≤ A) (o : A 1 = 0) : Integrable A κ ∧ ∫ z, A z ∂κ ≤ d := by
  have c := a.2
  have h {η : ℝ} (q : 0 < η) : ∃ T, Continuous T ∧ (∀ z, dist (T z) (A z) ≤ 2 * η) ∧ ∫⁻ z, .ofReal (T z) ∂κ ≤ .ofReal d := by
    obtain ⟨T, t, u, l⟩ := 𝓔.exists_tame_le (F := fun z => max (A z - η) 0) (by fun_prop)
      (a.1.1.compact.comp_left (g := fun x => max (x - η) 0) (by simp [q.le])) (fun _ => le_max_right ..) q
    have le (z) : T z ≤ A z := (u z).trans (max_le (by linarith) (p z))
    have z : T =ᶠ[𝓝 1] 0 := ((c.tendsto 1).eventually_le_const (o ▸ q)).mono fun z h => le_antisymm ((u z).trans (by simpa)) (t.nonneg z)
    obtain ⟨i, v⟩ := of_far g k t (notMem_tsupport_iff_eventuallyEq.2 z)
    refine ⟨T, t.2, fun z => abs_le.2 ⟨by linarith [le_of_max_le_left (l z)], by linarith [le z]⟩, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall t.nonneg)]
    exact ENNReal.ofReal_le_ofReal (sub_nonneg.1 ((a.sub g v).nonneg g (sub_nonneg.2 le) (by simp [o, z.eq_of_nhds])))
  choose T t near l using fun n : ℕ => h (η := 1 / (n + 1)) (by positivity)
  have lim (z) : Tendsto (T · z) atTop (𝓝 (A z)) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (near · z)
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
  have f := (lintegral_liminf_le (μ := κ) (u := atTop) fun n => (t n).measurable.ennreal_ofReal).trans (liminf_le_of_frequently_le' (.of_forall l))
  simp only [(ENNReal.tendsto_ofReal (lim _)).liminf_eq] at f
  have i : Integrable A κ := ⟨c.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall p)).2 (f.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨i, by rwa [← ofReal_integral_eq_lintegral_ofReal i (.of_forall p), ENNReal.ofReal_le_ofReal_iff (a.nonneg g p o)] at f⟩

theorem integral_le_weil (a : A ∈ flowTestFunctions Z) (o : A 1 = 0) (p : ∀ᶠ z in 𝓝 1, 0 ≤ A z) : Integrable A κ ∧ ∫ z, A z ∂κ ≤ weil S A := by
  obtain ⟨T, t, s, l⟩ := exists_add_nonneg 𝓔 (flowTestFunctions.isBdd a) (isOpen_compl_singleton (x := 1)) (by simpa [mem_closure_iff_frequently] using p)
  rw [subset_compl_singleton_iff] at s
  obtain ⟨i, v⟩ := Value.of_far g k t s
  obtain ⟨j, h⟩ := ((Value.of_test a).add g v).integral_le g k l (by simp [o, image_eq_zero_of_notMem_tsupport s])
  replace j : Integrable A κ := by simpa using j.sub i
  exact ⟨j, by linarith [integral_add' j i]⟩

end FiniteCoverTheory.Diffusion.Levy
