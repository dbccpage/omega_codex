import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AsaiMeanBound.EulerProduct
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AsaiMeanBound.LandauLemma
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.ShiftedNormBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.BasicEstimates
noncomputable section
open Filter Topology MeasureTheory Real ArtinGalois.AW ArtinGalois.AW.Places
open scoped ComplexConjugate
namespace ArtinSoluble.X.Fr.AsaiMeanBound
open scoped Classical
open ArtinGalois.AsaiFamilyMasses (IsAs AsC AsaiGrowthBound)
variable {B : Base} {W : TowerWithFamilies B} {c : Consts}

set_option maxHeartbeats 600000

attribute [local simp] Circle.norm_coe

def eta (v : B.V) : ℝ := if B.split v then 1 else -1
variable (W) in
def cen (v : B.V) (g : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ) : ℝ :=
  if v ∈ W.S then 0 else if B.split v then ‖g.trace‖ ^ 2 - 1 else 1 - g.trace.re

theorem norm_tracePower_le (i g p) : ‖off W.S (W.tracePowerAtPrime i · g) p‖ ≤ W.N := by
  have : ‖((g (pl p)).1.1 ^ deg p).trace‖ ≤ W.N :=
    (norm_sum_le_of_le _ fun j _ => entry_norm_bound_of_unitary (pow_mem (g (pl p)).1.2 (deg p)) j j).trans (by simp [TowerWithFamilies.N])
  simp only [off, TowerWithFamilies.tracePowerAtPrime]; split_ifs <;> simp [smul_pow, this]

theorem tracePower_eq (i g) {p : B.P} {v} (e : pl p = v) : W.tracePowerAtPrime i p g = if B.split v then
    (if side p then conj (((W.ζ i v : ℂ) • (g v).1.1) ^ deg p).trace else (((W.ζ i v : ℂ) • (g v).1.1) ^ deg p).trace) else ((g v).1.1 ^ deg p).trace := e ▸ rfl

theorem lead_eq (i g v) : lead (off W.S (W.tracePowerAtPrime i · g)) v = if v ∈ W.S then 0 else cen W v (g v).1.1 + eta v := by
  by_cases h : v ∈ W.S <;> by_cases k : B.split v <;> simp [lead, off, tracePower_eq i g (place_primeAbove v), cen, eta, h, k]
  ring

variable (A : W.Ax c) (H : Mertens (lq (B := B)))
include A

theorem cen_mean (v) (α β : ℝ) : ∫ g, α + β * (2 * cen W v g.1.1) ∂W.hμ v = α := by
  have := A.a3.prob v; have := A.a3.inv v
  have key {f : grp W.n (B.split v) → ℂ} (i : Integrable f (W.hμ v)) (e : ∫ g, f g ∂W.hμ v = 1) (β : ℝ) : ∫ g, (α - β) + β * (f g).re ∂W.hμ v = α := by
    rw [integral_add (integrable_const _) (by exact i.re.const_mul β), integral_const_mul, show ∫ g, (f g).re ∂W.hμ v = _ from integral_re i, e]; simp
  unfold cen; split_ifs with h k
  · simp
  · refine .trans (congrArg _ (funext fun g => ?_)) (key (integ _ fun g => conj g.trace * g.trace) (mean_split _ k) (2 * β))
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; ring
  · exact .trans (congrArg _ (funext fun g => by ring)) (key (integ _ fun g => g.trace) (mean_inert _ k) (-2 * β))

include H

theorem exp_mean (E : W.EventuallyWithUniformConstant fun i K => ∀ f ∈ W.Len i (1 * W.T i ^ (1 : ℝ)), ‖W.E i f - W.E₀ i f‖ ≤ K * W.X i ^ (-c.y / 2) * W.nrm i 2 f) :
    ∃ K, ∀ᶠ x in atTop, ∀ i, W.T i = exp (exp x) →
      ∑ τ, W.mass i τ * (1 + exp (∑' v, tt (exp (-x)) (lq v) * (2 * cen W v ((W.ev i τ).2 v).1.1))) ≤ K := by
  obtain ⟨_, poly⟩ := ArtinGalois.MeanValueTheory.basicEstimates_holds.1.2.2.1 B c W A.pl A.a3
  have := A.a3.prob
  have l0 (v : B.V) : 0 ≤ lq v := by linarith [lq_ge A.pl v]
  obtain ⟨K, hK⟩ := H.majorant l0 W.μK (M := 2 * (W.N * W.N + W.N + 1)) (by positivity)
  obtain ⟨K₁, T₀, k1, E⟩ := E
  obtain ⟨K₂, h2⟩ := A.a3.l31 2 one_le_two (W.N * c.y / 2) (by unfold TowerWithFamilies.N Consts.y Consts.ϑ; positivity)
  refine ⟨|1 + K₁ * K₂| * 1 + |1 + K₁ * K₂| * K, ?_⟩
  filter_upwards [hK, (tendsto_exp_atTop.comp tendsto_exp_atTop).eventually_ge_atTop T₀] with x hx big i eT
  obtain ⟨mo, -, -, po, -⟩ := poly i
  have T1 := one_le_two.trans (A.T1 i)
  let P (l : ℝ) (f : W.K → ℝ) := (fun g => (f g : ℂ)) ∈ W.LenK i (exp l)
  have cg {l f} {h : W.K → ℂ} (m : h ∈ W.LenK i (exp l)) (e : ∀ g, h g = (f g : ℝ)) : P l f := by rwa [funext e] at m
  have F : Filt P := ⟨fun h l => mo (exp_le_exp.2 l) h,
    fun c => cg (Submodule.smul_mem _ (c : ℂ) (Submodule.subset_span ⟨0, by simp, by simp [len], rfl⟩)) (by simp [mono]),
    fun a b => cg (add_mem a b) (by simp), fun a b => cg (mo (exp_add ..).ge ((po _ _ a).2.2.2.2 _ _ b)) (by simp)⟩
  have up {f} (m : P (exp x) f) (f0 : ∀ g, 0 ≤ f g) : ∑ τ, W.mass i τ * f (W.ev i τ).2 ≤ |1 + K₁ * K₂| * ∫ g, f g ∂W.μK := by
    replace m := mo eT.ge m
    obtain ⟨o, -, -, pt⟩ := ArtinGalois.MeanValueTheory.basicEstimates_holds.1.2.2.2.2.2.2 B c W A i
    have e := E i (big.trans eT.ge) (fun z => f z.2) (by simpa using (po _ _ m).2.2.2.1)
    simp only [(pt _).1, (pt _).2.2.2, TowerWithFamilies.E, TowerWithFamilies.X, integral_complex_ofReal] at e
    grw [h2 i _ T1 _ m, ← Complex.re_le_norm] at e
    have one : (W.T i ^ W.N) ^ (-c.y / 2) * W.T i ^ (W.N * c.y / 2) = 1 := by
      rw [eT, ← exp_nat_mul, ← exp_mul, ← exp_mul, ← exp_add, exp_eq_one_iff]; ring
    simp [TowerWithFamilies.integralLpNorm, abs_of_nonneg (f0 _)] at e
    exact .trans (by linear_combination e + K₁ * K₂ * (∫ g, f g ∂W.μK) * one) (mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg f0))
  obtain ⟨f, pf, le, int⟩ := hx P (fun v g => 2 * cen W v (g v).1.1) F (fun v => F.smul 2 <| by
    by_cases h : v ∈ W.S
    · exact cg (zero_mem _) (by simp [cen, h])
    have m : W.x i (p1 v) ∈ W.LenK i (exp (log (B.q v))) := Submodule.subset_span ⟨.single (p1 v) 1,
      fun p k => by rwa [((Finsupp.mem_support_single ..).1 k).1], by simpa [len, nm] using le_exp_log _, by simp [mono]⟩
    have s := (po _ _ m).2.2.1
    by_cases k : B.split v
    · refine cg (mo (by rw [lq, if_pos k, two_mul, exp_add]) ((po _ _ m).2.2.2.2 _ _ s) |> (sub_mem · (F.mono (F.const 1) (mul_nonneg two_pos.le (l0 v))))) fun g => ?_
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj']
      simp [TowerWithFamilies.x, tracePower_eq i g (place_primeAbove v), cen, mu, h, k]
    · refine cg (mo (by rw [lq, if_neg k, mul_div_cancel₀ _ two_ne_zero]) (Submodule.smul_mem _ (-2⁻¹) (add_mem m s))) fun g => ?_
      simp only [Pi.smul_apply, Pi.add_apply, Pi.star_apply, Complex.star_def, Complex.add_conj]
      simp [TowerWithFamilies.x, tracePower_eq i g (place_primeAbove v), cen, mu, h, k]) (fun v g => by
    by_cases h : v ∈ W.S
    · rw [cen, if_pos h, mul_zero, abs_zero]; positivity
    have := lead_le (norm_tracePower_le i g) v
    rw [lead_eq, if_neg h, eta, abs_le] at this
    push_cast; rw [abs_le]; split_ifs at this <;> constructor <;> linarith) fun S α β => by
    simp only [← Finset.prod_coe_sort S]
    refine (integral_restrict_infinitePi (s := S) W.hμ (f := fun g => ∏ v : S, (α v + β v * (2 * cen W v (g v).1.1))) ?_).trans
      ((integral_fintype_prod_eq_prod fun (v : S) (g : grp W.n (B.split v)) => α v + β v * (2 * cen W v g.1.1)).trans (by simp only [cen_mean A]))
    exact (Finset.measurable_prod _ fun (v : S) _ => (Continuous.measurable (f := fun g : grp W.n (B.split v) => α v + β v * (2 * cen W v g.1.1))
      (by unfold cen; split_ifs <;> fun_prop)).comp (measurable_pi_apply v)).aestronglyMeasurable
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add (by simpa using up (F.mono (F.const 1) (exp_pos x).le) fun _ => zero_le_one) ?_
  grw [← int, ← up pf fun g => (exp_pos _).le.trans (le g)]
  exact Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (le _) (A.a5.pos i τ)

theorem value_le (hη : ∃ C, ∀ᶠ x in atTop, ∑' v : B.V, tt (exp (-x)) (lq v) * eta v ≤ C) {E C : ℝ} (h42 : AsaiGrowthBound W W.N E) (C0 : 0 < C) :
    ∃ K > 0, ∀ᶠ x in atTop, ∀ i g f (z : ℝ), B.rank f = W.N → B.cond f ≤ C * exp (exp x) ^ W.N →
      (∀ p, pl p ∉ W.S → W.dat f p = W.tracePowerAtPrime i p g / (√(deg p * nm p) : ℝ)) → (∃ G, IsAs W (-1) f G) → 0 < z → AsC W (-1) f 0 = 0 →
      deriv (AsC W (-1) f) 0 = z → z ^ 2 ≤ K * (1 + exp (∑' v, tt (exp (-x)) (lq v) * (2 * cen W v (g v).1.1))) := by
  obtain ⟨r, r0, r1, er⟩ : ∃ r > 0, r ≤ 1 / 4 ∧ -1 / ((W.N : ℝ) ^ 2 + 1) = -4 * r :=
    ⟨((W.N : ℝ) ^ 2 + 1)⁻¹ / 4, by positivity, by gcongr; exact inv_le_one_of_one_le₀ (by simp), by ring⟩
  obtain ⟨C₁, h1⟩ := hη
  obtain ⟨C₂, h2⟩ := re_logEulerProduct_le A.pl H W.N
  obtain ⟨K, hK⟩ := h42 1 one_pos
  obtain ⟨d, -, lan⟩ := landau_real r0
  refine ⟨_, exp_pos (d * (1 + W.N * (|E| + 1)) + 2 * |C₁ + C₂ + W.S.card|), ?_⟩
  filter_upwards [h1, tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds r0),
    (tendsto_exp_atTop.comp tendsto_exp_atTop).eventually_ge_atTop (|K| * 2 * (C * 2) ^ (|E| + 1) / (2 * r))] with x h1 sm big i g f z rk cd dat ex z0 g0 g1
  obtain ⟨an, eq⟩ : IsAs W (-1) f (AsC W (-1) f) := by rw [AsC, dif_pos ex]; exact ex.choose_spec
  replace hK := hK (-1) f rk.le
  generalize AsC W (-1) f = G at an eq hK g0 g1
  rw [rk, er] at an
  have b := norm_tracePower_le i g
  have ed : W.dat f = fun p => off W.S (W.tracePowerAtPrime i · g) p / (√(deg p * nm p) : ℝ) := funext fun p => by
    by_cases h : pl p ∈ W.S
    exacts [by simp [TowerWithFamilies.dat, off, h], by simp [dat p h, off, h]]
  have eZ (u : ℂ) (h : 0 < u.re) : dslope G 0 u = Complex.exp (logEulerProduct (off W.S (W.tracePowerAtPrime i · g)) u) := by
    have := (an.mono (s := {u : ℂ | 0 < u.re}) fun u (h : 0 < u.re) => show _ < u.re by linarith).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_id.mul (logEulerProduct_analytic A.pl H b).cexp) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp)
      (((Complex.continuous_re.tendsto 1).eventually_const_lt one_half_lt_one).mono fun u k => by rw [eq u k, ed, asaiSeries_eq_exp A.pl H b (by linarith)]) h
    have n := Complex.ne_zero_of_re_pos h
    simp [dslope_of_ne _ n, slope, this, g0, n]
  have dG : DifferentiableOn ℂ G (Metric.ball 0 (2 * r)) := an.differentiableOn.mono fun u h =>
    show _ < u.re by linarith [(abs_le.1 u.abs_re_le_norm).1, mem_ball_zero_iff.1 h]
  have s0 := exp_pos (-x)
  have L := lan (dslope G 0) (exp x + W.N * exp x * (|E| + 1)) (exp (-x) / 2) (by positivity) ⟨by positivity, by linarith⟩
    ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ (by positivity))).2 dG) (fun u h => by
      refine (Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := |K| * 2 * (C * exp (exp x) ^ W.N * 2) ^ (|E| + 1)) dG (fun u h => ?_) h).trans ?_
      · obtain ⟨w, rfl⟩ : ∃ w, u = w / 2 := ⟨2 * u, by ring⟩
        replace h : ‖w‖ / 2 < 2 * r := by simpa using h
        have ⟨a, b⟩ := abs_le.1 w.abs_re_le_norm
        have c1 := (A.a4.rank f).2
        rw [g0, mem_closedBall_zero_iff]
        refine (hK w (by linarith) (by linarith)).trans (mul_le_mul (mul_le_mul (le_abs_self K) ((norm_add_le _ _).trans (by rw [norm_one]; linarith))
          (norm_nonneg _) (abs_nonneg _)) ((rpow_le_rpow_of_exponent_le (z := |E| + 1) (one_le_mul_of_one_le_of_one_le c1 (by simp)) ?_).trans
          (by gcongr; linarith)) (by positivity) (by positivity))
        linarith [mul_le_mul (le_abs_self E) (max_le (by linarith : -w.re ≤ 1) zero_le_one) (le_max_right ..) (abs_nonneg _)]
      · rw [mul_right_comm C, mul_rpow (by positivity) (by positivity), ← mul_assoc, mul_div_right_comm, exp_add, exp_mul, exp_nat_mul]
        exact mul_le_mul_of_nonneg_right big (by positivity)) (by simp [g1, z0.ne']) fun u h => eZ u h ▸ Complex.exp_ne_zero _
  rw [dslope_same, g1, Complex.norm_of_nonneg z0.le, eZ _ (half_pos s0), Complex.norm_exp, log_exp] at L
  have l2 := h2 _ b (fun p => by
    have := (((ArtinGalois.MeanValueTheory.basicEstimates_holds.1.2.2.1 B c W A.pl A.a3).2 i).2.2.1 p g).1
    have d : deg p ≠ 0 := p.1.2.2.ne_zero
    have m : mu (bar p) = conj (mu p) := by simp [mu]
    simp [TowerWithFamilies.x, m, d] at this
    by_cases h : pl p ∈ W.S <;> simp [off, h, this]) _ s0
  have sm {a : B.V → ℝ} {M} (h : ∀ v, |a v| ≤ M) := (((H.1 _ s0).norm.mul_right M).of_norm_bounded (f := fun v => tt (exp (-x)) (lq v) * a v)
    fun v => norm_mul_le_of_le le_rfl (h v)).hasSum
  have e1 (v : B.V) : |eta v| ≤ 1 := by unfold eta; split_ifs <;> simp
  have l3 : ∑ v ∈ W.S, (-1) ≤ ∑ v ∈ W.S, tt (exp (-x)) (lq v) * eta v := Finset.sum_le_sum fun v _ => by
    have : tt (exp (-x)) (lq v) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [lq_ge A.pl v]))
    unfold eta; split_ifs <;> linarith [tt_pos (exp (-x)) (lq v)]
  have l4 := (((((sm (lead_le b)).sub (sm e1)).add (hasSum_subtype_iff_indicator.1 (W.S.hasSum fun v => tt (exp (-x)) (lq v) * eta v))).mul_left 2).congr_fun
    (g := fun v => tt (exp (-x)) (lq v) * (2 * cen W v (g v).1.1)) fun v => by
      by_cases h : v ∈ W.S
      exacts [by simp [lead_eq, h, cen], by simp [lead_eq, h]; ring]).tsum_eq
  rw [show d * (exp (-x) / 2) * (exp x + W.N * exp x * (|E| + 1)) = d * (1 + W.N * (|E| + 1)) / 2 by rw [exp_neg]; field_simp, add_max, le_max_iff] at L
  rw [Finset.sum_const, nsmul_eq_mul] at l3
  rw [← exp_log z0, sq, mul_one_add (exp _), ← exp_add, ← exp_add]
  obtain L | L := L
  · exact le_add_of_le_of_nonneg (exp_le_exp.2 (by linarith only [L, abs_nonneg (C₁ + C₂ + W.S.card)])) (exp_pos _).le
  · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.2 (by linarith only [L, h1, l2, l3, l4, le_abs_self (C₁ + C₂ + W.S.card)]))

end ArtinSoluble.X.Fr.AsaiMeanBound
