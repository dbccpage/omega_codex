import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem continuousAt_tsum_of_eventually_bound {ι X : Type*} [TopologicalSpace X] (f : ι → X → ℂ) (x₀ : X)
    (S : Set ι) (hS : S.Finite) (b : ι → ℝ) (hb : Summable b)
    (hf : ∀ᶠ x in 𝓝 x₀, ∀ l ∉ S, ‖f l x‖ ≤ b l) (hc : ∀ l, ContinuousAt (f l) x₀) :
    ContinuousAt (fun x => ∑' l, f l x) x₀ := by
  have hs : Summable (fun l => if l ∈ S then ‖f l x₀‖ + 1 else b l) := by
    refine hb.congr_cofinite ?_
    filter_upwards [hS.compl_mem_cofinite] with l hl
    exact (if_neg hl).symm
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ l ∈ S, ‖f l x‖ ≤ ‖f l x₀‖ + 1 := by
    rw [eventually_all_finite hS]
    intro l _
    exact (hc l).norm.eventually (eventually_le_nhds (lt_add_one _))
  refine tendsto_tsum_of_dominated_convergence (f := fun x l => f l x) hs hc ?_
  filter_upwards [hf, h1] with x h h' l
  split_ifs with hl
  · exact h' l hl
  · exact h l hl

private def WeierstrassLatticePoint (l : Fin 2 → ℤ) (x : ℍ × V) : ℂ := 2 * ((x.1 : ℂ) * l 0 + l 1)
private def WeierstrassDenominator (l : Fin 2 → ℤ) (x : ℍ × V) : ℂ := zz x.1 x.2 - 1 - WeierstrassLatticePoint l x
private def WeierstrassSummand (l : Fin 2 → ℤ) (x : ℍ × V) : ℂ :=
  1 / WeierstrassDenominator l x ^ 2 - 1 / WeierstrassLatticePoint l x ^ 2

private theorem continuous_weierstrassLatticePoint (l : Fin 2 → ℤ) : Continuous (WeierstrassLatticePoint l) := by
  unfold WeierstrassLatticePoint; fun_prop

private theorem continuous_zz_sub_one : Continuous (fun x : ℍ × V => zz x.1 x.2 - 1) := by
  unfold zz; fun_prop

private theorem continuous_weierstrassDenominator (l : Fin 2 → ℤ) : Continuous (WeierstrassDenominator l) :=
  continuous_zz_sub_one.sub (continuous_weierstrassLatticePoint l)

private theorem r_mul_norm_le_weierstrassLatticePoint (l : Fin 2 → ℤ) (x : ℍ × V) :
    EisensteinSeries.r x.1 * ‖l‖ ≤ ‖WeierstrassLatticePoint l x‖ := by
  by_cases hl : l = 0
  · simp [hl]
  have := EisensteinSeries.r_mul_max_le x.1 hl
  rw [WeierstrassLatticePoint, norm_mul, mul_comm (x.1 : ℂ)]
  have h0 := norm_nonneg ((l 0 : ℂ) * (x.1 : ℂ) + l 1)
  simp only [Complex.norm_ofNat]
  linarith

private theorem continuous_one_div_weierstrassLatticePoint_sq (l : Fin 2 → ℤ) : Continuous (fun x => 1 / WeierstrassLatticePoint l x ^ 2) := by
  by_cases hl : l = 0
  · simp [hl, WeierstrassLatticePoint, continuous_const]
  refine continuous_const.div ((continuous_weierstrassLatticePoint l).pow 2) fun x => pow_ne_zero _ ?_
  exact norm_pos_iff.1 ((mul_pos (EisensteinSeries.r_pos _) (norm_pos_iff.2 hl)).trans_le
    (r_mul_norm_le_weierstrassLatticePoint l x))

private theorem continuousAt_weierstrassSummand (l : Fin 2 → ℤ) (x : ℍ × V) (h : WeierstrassDenominator l x ≠ 0) :
    ContinuousAt (WeierstrassSummand l) x :=
  (continuousAt_const.div ((continuous_weierstrassDenominator l).pow 2).continuousAt (pow_ne_zero _ h)).sub
    (continuous_one_div_weierstrassLatticePoint_sq l).continuousAt

private theorem continuous_eisensteinSeries_r : Continuous EisensteinSeries.r := by
  unfold EisensteinSeries.r EisensteinSeries.r1
  refine continuous_im.min (Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) ?_))
  intro z
  have := z.im_pos
  positivity

private theorem exists_summable_bound_weierstrassSummand (x₀ : ℍ × V) : ∃ (S : Set (Fin 2 → ℤ)) (b : (Fin 2 → ℤ) → ℝ),
    S.Finite ∧ Summable b ∧ ∀ᶠ x in 𝓝 x₀, ∀ l ∉ S, ‖WeierstrassSummand l x‖ ≤ b l := by
  obtain ⟨c, hc, hc'⟩ := exists_between (EisensteinSeries.r_pos x₀.1)
  obtain ⟨R, hR⟩ := exists_gt ‖zz x₀.1 x₀.2 - 1‖
  have hR0 : 0 < R := (norm_nonneg _).trans_lt hR
  refine ⟨Metric.closedBall 0 (2 * R / c), fun l => 10 * R * (c ^ (-3 : ℝ) * ‖l‖ ^ (-3 : ℝ)),
    (isCompact_closedBall _ _).finite_of_discrete,
    ((EisensteinSeries.summable_one_div_norm_rpow (by norm_num)).mul_left _).mul_left _, ?_⟩
  filter_upwards [(continuous_eisensteinSeries_r.comp continuous_fst).continuousAt.eventually (eventually_ge_nhds hc'),
    continuous_zz_sub_one.norm.continuousAt.eventually (eventually_lt_nhds hR)] with x h1 h2 l hl
  rw [mem_closedBall_zero_iff, not_le, div_lt_iff₀' hc] at hl
  have h3 : c * ‖l‖ ≤ ‖WeierstrassLatticePoint l x‖ :=
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (r_mul_norm_le_weierstrassLatticePoint l x)
  refine (PeriodPair.weierstrassP_bound R hR0 _ h2 _ (hl.le.trans h3)).trans ?_
  rw [← Real.mul_rpow hc.le (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by linarith) h3 (by norm_num)

private theorem summable_weierstrassSummand (x : ℍ × V) : Summable (fun l => WeierstrassSummand l x) := by
  obtain ⟨S, b, hS, hb, h⟩ := exists_summable_bound_weierstrassSummand x
  refine Summable.of_norm_bounded_eventually hb ?_
  filter_upwards [hS.compl_mem_cofinite] with l hl using h.self_of_nhds l hl

private theorem weierstrassDenominator_eq_zero_iff (l : Fin 2 → ℤ) (x : ℍ × V) :
    WeierstrassDenominator l x = 0 ↔ x.2 0 = 2 * l 0 ∧ x.2 1 - 1 = 2 * l 1 := by
  unfold WeierstrassDenominator WeierstrassLatticePoint zz
  constructor
  · intro h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp at him hre
    have h0 : x.2 0 = 2 * l 0 := mul_left_cancel₀ x.1.im_pos.ne' (by linarith)
    rw [h0] at hre
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    rw [h0, eq_add_of_sub_eq h1]
    push_cast
    ring

private theorem pole_iff_exists_weierstrassDenominator_eq_zero (x : ℍ × V) : Pole x.2 ↔ ∃ l, WeierstrassDenominator l x = 0 := by
  simp only [weierstrassDenominator_eq_zero_iff, Pole, Lat]
  constructor
  · intro h
    choose l hl using h
    exact ⟨l, by simpa using hl 0, by simpa using hl 1⟩
  · rintro ⟨l, h0, h1⟩
    rw [Fin.forall_fin_two]
    exact ⟨⟨l 0, by simpa using h0⟩, ⟨l 1, by simpa using h1⟩⟩

theorem continuousOn_wp : ContinuousOn (fun x : ℍ × V => wp x.1 x.2) {x | ¬ Pole x.2} := by
  intro x hx
  obtain ⟨S, b, hS, hb, h⟩ := exists_summable_bound_weierstrassSummand x
  exact (continuousAt_tsum_of_eventually_bound WeierstrassSummand x S hS b hb h fun l =>
    continuousAt_weierstrassSummand l x fun h0 => hx ((pole_iff_exists_weierstrassDenominator_eq_zero x).2 ⟨l, h0⟩)).continuousWithinAt

theorem tendsto_wp_cocompact_of_pole (τ : ℍ) (v : V) (hv : Pole v) :
    Tendsto (fun x : ℍ × V => wp x.1 x.2) (𝓝[{x | ¬ Pole x.2}] (τ, v)) (cocompact ℂ) := by
  obtain ⟨l₀, hl₀⟩ := (pole_iff_exists_weierstrassDenominator_eq_zero (τ, v)).1 hv
  obtain ⟨S, b, hS, hb, h⟩ := exists_summable_bound_weierstrassSummand (τ, v)
  have hc := continuousAt_tsum_of_eventually_bound (fun l x => if l = l₀ then 0 else WeierstrassSummand l x) (τ, v) S hS b hb
    (by
      filter_upwards [h] with x hx l hl
      split_ifs
      · simpa using (norm_nonneg _).trans (hx l hl)
      · exact hx l hl)
    (by
      intro l
      by_cases hl : l = l₀
      · simp only [if_pos hl]; exact continuousAt_const
      · simp only [if_neg hl]
        refine continuousAt_weierstrassSummand l _ fun h0 => hl ?_
        obtain ⟨a0, a1⟩ := (weierstrassDenominator_eq_zero_iff _ _).1 h0
        obtain ⟨b0, b1⟩ := (weierstrassDenominator_eq_zero_iff _ _).1 hl₀
        have e0 : (l 0 : ℝ) = l₀ 0 := by linarith
        have e1 : (l 1 : ℝ) = l₀ 1 := by linarith
        funext k
        fin_cases k
        · exact_mod_cast e0
        · exact_mod_cast e1)
  have hg := ((hc.sub (continuous_one_div_weierstrassLatticePoint_sq l₀).continuousAt).norm.neg.tendsto).mono_left
    (nhdsWithin_le_nhds (s := {x : ℍ × V | ¬ Pole x.2}))
  have hd : Tendsto (fun x => WeierstrassDenominator l₀ x ^ 2) (𝓝[{x | ¬ Pole x.2}] (τ, v)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (((continuous_weierstrassDenominator l₀).pow 2).tendsto (τ, v)).mono_left
        (nhdsWithin_le_nhds (s := {x : ℍ × V | ¬ Pole x.2}))
      simp only [Pi.pow_apply, hl₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_ne_zero _ fun h0 => hx ((pole_iff_exists_weierstrassDenominator_eq_zero x).2 ⟨l₀, h0⟩)
  have hi := (tendsto_norm_inv_nhdsNE_zero_atTop.comp hd).atTop_add hg
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun x => ?_) hi
  have e : wp x.1 x.2 = WeierstrassSummand l₀ x + ∑' l, if l = l₀ then 0 else WeierstrassSummand l x :=
    (summable_weierstrassSummand x).tsum_eq_add_tsum_ite l₀
  have e' : (WeierstrassDenominator l₀ x ^ 2)⁻¹ = wp x.1 x.2 -
      ((∑' l, if l = l₀ then 0 else WeierstrassSummand l x) - 1 / WeierstrassLatticePoint l₀ x ^ 2) := by
    rw [e, WeierstrassSummand]; ring
  have := norm_sub_le (wp x.1 x.2)
    ((∑' l, if l = l₀ then 0 else WeierstrassSummand l x) - 1 / WeierstrassLatticePoint l₀ x ^ 2)
  rw [← e'] at this
  simp only [Function.comp, Pi.neg_apply, Pi.sub_apply]
  linarith

end PadicSections.GrothendieckTeichmullerTheory.R
