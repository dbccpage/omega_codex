import Mathlib.Analysis.Meromorphic.Order
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
open Filter Topology Complex
noncomputable section
namespace ArtinGaloisProofs.e_claim

theorem ident {f : ℂ → ℂ} (hf : MeromorphicOn f {z : ℂ | 0 < z.re}) (R : ℝ)
    (hR : ∀ z : ℂ, R < z.re → f z = 0) {x : ℂ} (hx : 0 < x.re) (hc : ContinuousAt f x) : f x = 0 := by
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  set z0 : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hz0 : z0 ∈ U := by
    show 0 < z0.re
    simp only [z0, Complex.ofReal_re]; positivity
  have h0 : meromorphicOrderAt f z0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    apply eventually_nhdsWithin_of_eventually_nhds
    have ho : IsOpen {z : ℂ | R < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hm : z0 ∈ {z : ℂ | R < z.re} := by
      show R < z0.re
      simp only [z0, Complex.ofReal_re]
      linarith [le_max_left R 0]
    filter_upwards [ho.mem_nhds hm] with z hz
    exact hR z hz
  have hxo : meromorphicOrderAt f x = ⊤ := by
    by_contra h
    exact hf.meromorphicOrderAt_ne_top_of_isPreconnected hU hx hz0 h h0
  have hev := meromorphicOrderAt_eq_top_iff.1 hxo
  have t1 : Tendsto f (𝓝[≠] x) (𝓝 (f x)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto f (𝓝[≠] x) (𝓝 0) := tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique t1 t2

theorem log_tendsto : Tendsto (fun x : ℝ => Real.log (1 / x)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem const_div (C : ℝ) : Tendsto (fun x : ℝ => C / Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop log_tendsto

theorem near_bd {h : ℂ → ℂ} {y : ℝ} (hc : ContinuousAt h (y : ℂ)) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ‖h ((x : ℂ) + y)‖ ≤ ‖h y‖ + 1 := by
  have t : Tendsto (fun x : ℝ => h ((x : ℂ) + y)) (𝓝 0) (𝓝 (h y)) := by
    have : Tendsto (fun x : ℝ => (x : ℂ) + y) (𝓝 0) (𝓝 (y : ℂ)) := by
      have := ((Complex.continuous_ofReal.add continuous_const).tendsto (0 : ℝ) (f := fun x : ℝ => (x : ℂ) + (y : ℂ)))
      simpa using this
    exact hc.tendsto.comp this
  have := (t.norm).eventually (gt_mem_nhds (lt_add_one ‖h y‖))
  exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ hx => hx.le

theorem core {r : ℕ} (L P : ℂ → ℂ) (y : Fin r → ℝ) (H Zi : Fin r → ℂ → ℂ) (R : ℝ) (c : ℂ)
    (hL : DifferentiableOn ℂ L {z | 0 < z.re}) (hP : Differentiable ℂ P)
    (hHm : ∀ i, MeromorphicOn (H i) Set.univ) (hHa : ∀ i (z : ℂ), z.re ≠ 0 → AnalyticAt ℂ (H i) z)
    (hR : ∀ z : ℂ, R < z.re → exp (L z) = (∏ i, H i (z + y i)) * P z)
    (hZ : ∀ i, y i = 0 → (∀ x : ℝ, 0 < x → exp (Zi i x) = H i x) ∧
      Tendsto (fun x : ℝ => Zi i x / (Real.log (1 / x) : ℂ)) (𝓝[>] 0) (𝓝 0))
    (hc : Tendsto (fun x : ℝ => L x / (Real.log (1 / x) : ℂ)) (𝓝[>] 0) (𝓝 c)) : c.re ≤ 0 := by
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hLa : ∀ z ∈ U, AnalyticAt ℂ L z := fun z hz => hL.analyticAt (hUo.mem_nhds hz)
  set M : ℂ → ℂ := fun z => (∏ i, H i (z + y i)) * P z
  set f : ℂ → ℂ := fun z => exp (L z) - M z
  have hfm : MeromorphicOn f U := by
    intro z hz
    have h1 : MeromorphicAt (fun z => exp (L z)) z := (hLa z hz).cexp.meromorphicAt
    have h2 : MeromorphicAt M z := by
      refine MeromorphicAt.mul ?_ (hP.analyticAt z).meromorphicAt
      refine MeromorphicAt.fun_prod fun i _ => ?_
      have ha : AnalyticAt ℂ (fun w : ℂ => w + (y i : ℂ)) z := analyticAt_id.add analyticAt_const
      exact MeromorphicAt.comp_analyticAt (g := fun w : ℂ => w + (y i : ℂ)) (f := H i) (hHm i _ (Set.mem_univ _)) ha
    exact h1.sub h2
  have hne : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ ∀ i, x + y i ≠ 0 := by
    have h0 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := eventually_mem_nhdsWithin
    refine h0.and ?_
    rw [Filter.eventually_all]
    intro i
    by_cases hy : y i = 0
    · filter_upwards [h0] with x hx
      rw [hy, add_zero]; exact hx.ne'
    · apply nhdsWithin_le_nhds
      have ho : IsOpen {x : ℝ | x + y i ≠ 0} := isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
      exact ho.mem_nhds (by simpa using hy)
  have hid : ∀ᶠ x : ℝ in 𝓝[>] 0, exp (L x) = M x := by
    filter_upwards [hne] with x hx
    have hxr : 0 < (x : ℂ).re := by simpa using hx.1
    have hcont : ContinuousAt f x := by
      refine ((hLa _ hxr).cexp.continuousAt).sub ?_
      refine ContinuousAt.mul ?_ (hP.continuous.continuousAt)
      refine tendsto_finsetProd _ fun i _ => ?_
      have hre : ((x : ℂ) + y i).re ≠ 0 := by simpa using hx.2 i
      exact ContinuousAt.comp (g := H i) (f := fun z : ℂ => z + (y i : ℂ)) (x := (x : ℂ)) (hHa i _ hre).continuousAt
        ((continuous_id.add continuous_const).continuousAt)
    have := ident hfm R (fun z hz => by simp only [f]; rw [hR z hz]; ring) hxr hcont
    exact sub_eq_zero.1 this
  set g : Fin r → ℝ → ℝ := fun i x => if y i = 0 then (Zi i x).re else Real.log (‖H i (y i)‖ + 1)
  have hg : ∀ i, ∀ᶠ x : ℝ in 𝓝[>] 0, ‖H i ((x : ℂ) + y i)‖ ≤ Real.exp (g i x) := by
    intro i
    by_cases hy : y i = 0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [g, if_pos hy, hy, Complex.ofReal_zero, add_zero]
      rw [← (hZ i hy).1 x hx, Complex.norm_exp]
    · have hre : ((y i : ℝ) : ℂ).re ≠ 0 := by simpa using hy
      filter_upwards [near_bd (hHa i _ hre).continuousAt] with x hx
      simp only [g, if_neg hy]
      rw [Real.exp_log (by positivity)]
      exact hx
  have hPb : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖P ((x : ℂ) + ((0 : ℝ) : ℂ))‖ ≤ ‖P ((0 : ℝ) : ℂ)‖ + 1 :=
    near_bd hP.continuous.continuousAt
  set gP : ℝ := Real.log (‖P ((0 : ℝ) : ℂ)‖ + 1)
  have hbound : ∀ᶠ x : ℝ in 𝓝[>] 0, (L x).re ≤ ∑ i, g i x + gP := by
    have hall := (Filter.eventually_all.2 hg)
    filter_upwards [hid, hall, hPb] with x hx hgx hpx
    have e1 : Real.exp (L x).re = ‖M x‖ := by rw [← Complex.norm_exp, hx]
    have e2 : ‖M x‖ ≤ (∏ i, Real.exp (g i x)) * Real.exp gP := by
      simp only [M, norm_mul, norm_prod]
      apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
      · exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hgx i
      · rw [Real.exp_log (by positivity)]; simpa using hpx
    rw [← Real.exp_sum, ← Real.exp_add] at e2
    exact Real.exp_le_exp.1 (e1 ▸ e2)
  have hlim : Tendsto (fun x : ℝ => (∑ i, g i x + gP) / Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => ∑ i, g i x / Real.log (1 / x) + gP / Real.log (1 / x)) (𝓝[>] 0) (𝓝 (∑ _i : Fin r, (0 : ℝ) + 0)) := by
      refine (tendsto_finsetSum _ fun i _ => ?_).add (const_div gP)
      by_cases hy : y i = 0
      · simp only [g, if_pos hy]
        have := (Complex.continuous_re.tendsto 0).comp (hZ i hy).2
        refine this.congr' ?_
        filter_upwards with x
        simp only [Function.comp]; rw [Complex.div_ofReal_re]
      · simp only [g, if_neg hy]; exact const_div _
    simp only [Finset.sum_const_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards with x
    rw [add_div, Finset.sum_div]
  have hre : Tendsto (fun x : ℝ => (L x).re / Real.log (1 / x)) (𝓝[>] 0) (𝓝 c.re) := by
    have := (Complex.continuous_re.tendsto c).comp hc
    refine this.congr' ?_
    filter_upwards with x
    simp only [Function.comp]; rw [Complex.div_ofReal_re]
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < Real.log (1 / x) := log_tendsto.eventually (eventually_gt_atTop 0)
  refine le_of_tendsto_of_tendsto hre hlim ?_
  filter_upwards [hbound, hpos] with x hb hp
  exact div_le_div_of_nonneg_right hb hp.le

end ArtinGaloisProofs.e_claim
