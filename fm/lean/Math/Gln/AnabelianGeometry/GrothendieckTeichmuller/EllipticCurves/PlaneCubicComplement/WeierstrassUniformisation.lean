import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.PlaneCubicComplement.Defs

namespace PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement

open Set Metric Complex Filter Topology
open scoped ComplexConjugate Real Matrix

variable {P : Poly}

open PeriodPair

namespace WeierstrassUniformisation

theorem countable_lattice (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.1 (L.latticeEquivProd.injective.countable)

theorem preconnected_compl {s : Set ℂ} (hs : s.Countable) : IsPreconnected sᶜ :=
  (hs.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem eventually_notMem (L : PeriodPair) (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds a)] with w hw hw'
  exact fun h => hw' ⟨h, hw⟩

theorem eq_of_eventually {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : ∀ᶠ z in 𝓝[≠] a, f z = g z) : f a = g a :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h

theorem not_eq_cont (L : PeriodPair) {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘[L] z = g z := by
  intro h
  have hE := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have := eq_of_eventually (f := fun z => z ^ 2 * ℘[L - (0 : ℂ)] z + 1)
    (g := fun z => z ^ 2 * g z) (a := 0) (by fun_prop) (by fun_prop) (by
      filter_upwards [h, self_mem_nhdsWithin] with z hz hz0
      have h0 : z ≠ 0 := hz0
      have := L.weierstrassPExcept_add 0 z
      simp only [ZeroMemClass.coe_zero, sub_zero] at this
      rw [← hz, ← this]
      field_simp
      simp)
  simp at this

theorem not_deriv_zero (L : PeriodPair) : ¬ ∀ z ∈ (L.lattice : Set ℂ)ᶜ, ℘'[L] z = 0 := by
  intro h
  have hE := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have := eq_of_eventually (f := fun z => z ^ 3 * ℘'[L - (0 : ℂ)] z)
    (g := fun _ => 2) (a := 0) (by fun_prop) (by fun_prop) (by
      filter_upwards [eventually_notMem L 0, self_mem_nhdsWithin] with z hz hz0
      have h0 : z ≠ 0 := hz0
      have := L.derivWeierstrassPExcept_def 0 z
      simp only [ZeroMemClass.coe_zero, sub_zero] at this
      rw [this, h z hz]
      field_simp
      simp)
  simp at this

theorem hasDerivAt_wp (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] u) u := by
  have := (L.analyticOnNhd_weierstrassP u hu).differentiableAt.hasDerivAt
  rwa [L.deriv_weierstrassP] at this

theorem eventually_eq_zero_of_linear_ode {f g h : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hh : AnalyticAt ℂ h a) (f0 : f a = 0) (g0 : g a = 0) (df : deriv f =ᶠ[𝓝 a] g)
    (dg : deriv g =ᶠ[𝓝 a] h * f) : ∀ᶠ z in 𝓝 a, f z = 0 := by
  have e1 := hf.analyticOrderAt_deriv_add_one
  have e2 := hg.analyticOrderAt_deriv_add_one
  simp only [f0, g0, sub_zero] at e1 e2
  rw [analyticOrderAt_congr df] at e1
  rw [analyticOrderAt_congr dg, analyticOrderAt_mul hh hf] at e2
  have e1' : analyticOrderAt g a + 1 = analyticOrderAt f a := e1
  have e2' : analyticOrderAt h a + analyticOrderAt f a + 1 = analyticOrderAt g a := e2
  rw [← analyticOrderAt_eq_top]
  rw [← e2'] at e1'
  generalize analyticOrderAt f a = m at e1'
  generalize analyticOrderAt h a = n at e1'
  induction m using ENat.recTopCoe with
  | top => rfl
  | coe m =>
    exfalso
    induction n using ENat.recTopCoe with
    | top => simp at e1'
    | coe n =>
      norm_cast at e1'
      omega

theorem wp_surj_x (L : PeriodPair) (x : ℂ) : ∃ u, u ∉ L.lattice ∧ ℘[L] u = x := by
  classical
  by_contra hn
  push Not at hn
  let g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have hd : Differentiable ℂ g := by
    intro l
    by_cases hl : l ∈ L.lattice
    · have hE := (L.analyticAt_weierstrassPExcept l).differentiableAt
      have h1 : DifferentiableAt ℂ
          (fun z => (z - l) ^ 2 / (1 + (z - l) ^ 2 * (℘[L - l] z - 1 / l ^ 2 - x))) l :=
        DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds l] with z hz
      by_cases hzl : z = l
      · subst hzl
        simp [g, hl]
      · have hz' : z ∉ L.lattice := fun h => hz ⟨h, hzl⟩
        have h0 : z - l ≠ 0 := sub_ne_zero.2 hzl
        have e := L.weierstrassPExcept_add ⟨l, hl⟩ z
        simp only [g, hz', if_false]
        rw [← inv_div, ← e]
        congr 1
        dsimp only
        generalize 1 / l ^ 2 = c
        field_simp
        ring
    · have hE := (hasDerivAt_wp L hl).differentiableAt
      have h1 : DifferentiableAt ℂ (fun z => (℘[L] z - x)⁻¹) l :=
        DifferentiableAt.inv (by fun_prop) (sub_ne_zero.2 (hn l hl))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hl] with z hz
      have hz' : z ∉ L.lattice := hz
      simp [g, hz']
  have hb := (IsZLattice.isCompact_range_of_periodic L.lattice g hd.continuous
    fun z w hw => by
      have e := L.weierstrassP_add_coe z ⟨w, hw⟩
      dsimp only at e
      simp only [g, e, Submodule.add_mem_iff_left _ hw]).isBounded
  have e := hd.apply_eq_apply_of_bounded hb (L.ω₁ / 2) 0
  simp only [g, L.ω₁_div_two_notMem_lattice, if_false, zero_mem, if_true, inv_eq_zero] at e
  exact hn _ L.ω₁_div_two_notMem_lattice (sub_eq_zero.1 e)

end WeierstrassUniformisation

theorem mem_lattice_iff {L : PeriodPair} (h : L.ω₁ = 1) (u : ℂ) :
    u ∈ L.lattice ↔ u ∈ lat L.ω₂ := by
  rw [PeriodPair.mem_lattice, h]
  constructor
  · rintro ⟨m, n, e⟩
    exact ⟨m, n, by rw [← e, mul_one]⟩
  · rintro ⟨m, n, e⟩
    exact ⟨m, n, by rw [e, mul_one]⟩

theorem deriv_wp' (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
    deriv ℘'[L] u = 6 * ℘[L] u ^ 2 - L.g₂ / 2 := by
  have hA : AnalyticOnNhd ℂ (fun z => deriv ℘'[L] z - (6 * ℘[L] z ^ 2 - L.g₂ / 2))
      (L.lattice : Set ℂ)ᶜ := fun z hz => by
    have h1 := L.analyticOnNhd_weierstrassP z hz
    have h2 := (L.analyticOnNhd_derivWeierstrassP z hz).deriv
    fun_prop
  have key := L.analyticOnNhd_derivWeierstrassP.eq_zero_or_eq_zero_of_mul_eq_zero hA
    (fun z hz => by
      have h1 := WeierstrassUniformisation.hasDerivAt_wp L hz
      have h2 := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
      have h3 : HasDerivAt (fun w => ℘'[L] w ^ 2) _ z := h2.fun_pow 2
      have h4 : HasDerivAt (fun w => 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃) _ z :=
        (((h1.fun_pow 3).const_mul 4).fun_sub (h1.const_mul L.g₂)).sub_const L.g₃
      have h5 := h3.unique (h4.congr_of_eventuallyEq (by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
        exact L.derivWeierstrassP_sq w hw))
      norm_num at h5
      linear_combination h5 / 2)
    (WeierstrassUniformisation.preconnected_compl (WeierstrassUniformisation.countable_lattice L))
  rcases key with h | h
  · exact absurd h (WeierstrassUniformisation.not_deriv_zero L)
  · exact sub_eq_zero.1 (h u hu)

theorem wp_surj (L : PeriodPair) {x y : ℂ} (h : y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃) :
    ∃ u, u ∉ L.lattice ∧ ℘[L] u = x ∧ ℘'[L] u = y := by
  obtain ⟨u, hu, e⟩ := WeierstrassUniformisation.wp_surj_x L x
  have h2 := L.derivWeierstrassP_sq u hu
  rw [e, ← h] at h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact ⟨u, hu, e, h3⟩
  · refine ⟨-u, fun hm => hu (by simpa using hm), ?_, ?_⟩
    · rw [L.weierstrassP_neg, e]
    · rw [L.derivWeierstrassP_neg, h3, neg_neg]

theorem wp_inj (L : PeriodPair) {u u' : ℂ} (hu : u ∉ L.lattice) (hu' : u' ∉ L.lattice)
    (h : ℘[L] u = ℘[L] u') (h' : ℘'[L] u = ℘'[L] u') : u' - u ∈ L.lattice := by
  by_contra hc
  obtain ⟨c, rfl⟩ : ∃ c, u' = u + c := ⟨u' - u, by ring⟩
  rw [add_sub_cancel_left] at hc
  let S : Set ℂ := (L.lattice : Set ℂ) ∪ (fun z => z + c) ⁻¹' (L.lattice : Set ℂ)
  have hS : S.Countable := (WeierstrassUniformisation.countable_lattice L).union
    ((WeierstrassUniformisation.countable_lattice L).preimage (add_left_injective c))
  have hcl : IsClosed S := L.isClosed_lattice.union (L.isClosed_lattice.preimage (by fun_prop))
  have hm : ∀ z, z ∈ Sᶜ ↔ z ∉ L.lattice ∧ z + c ∉ L.lattice := fun z => by
    simp [S]
  have huS : u ∈ Sᶜ := (hm u).2 ⟨hu, hu'⟩
  have a1 : ∀ z, z + c ∉ L.lattice → AnalyticAt ℂ (fun w => ℘[L] (w + c)) z := fun z hz =>
    AnalyticAt.comp (f := fun w => w + c) (L.analyticOnNhd_weierstrassP _ hz) (by fun_prop)
  have a2 : ∀ z, z + c ∉ L.lattice → AnalyticAt ℂ (fun w => ℘'[L] (w + c)) z := fun z hz =>
    AnalyticAt.comp (f := fun w => w + c) (L.analyticOnNhd_derivWeierstrassP _ hz) (by fun_prop)
  have hA : AnalyticOnNhd ℂ (fun z => ℘[L] z - ℘[L] (z + c)) Sᶜ := fun z hz =>
    (L.analyticOnNhd_weierstrassP z ((hm z).1 hz).1).sub (a1 z ((hm z).1 hz).2)
  have hz0 := WeierstrassUniformisation.eventually_eq_zero_of_linear_ode (f := fun z => ℘[L] z - ℘[L] (z + c))
    (g := fun z => ℘'[L] z - ℘'[L] (z + c)) (h := fun z => 6 * (℘[L] z + ℘[L] (z + c))) (a := u)
    (hA u huS) ((L.analyticOnNhd_derivWeierstrassP u hu).sub (a2 u hu'))
    (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP u hu).add (a1 u hu')))
    (sub_eq_zero.2 h) (sub_eq_zero.2 h') (by
      filter_upwards [hcl.isOpen_compl.mem_nhds huS] with z hz
      obtain ⟨h1, h2⟩ := (hm z).1 hz
      exact ((WeierstrassUniformisation.hasDerivAt_wp L h1).fun_sub
        ((WeierstrassUniformisation.hasDerivAt_wp L h2).comp_add_const z c)).deriv) (by
      filter_upwards [hcl.isOpen_compl.mem_nhds huS] with z hz
      obtain ⟨h1, h2⟩ := (hm z).1 hz
      have d1 := (L.analyticOnNhd_derivWeierstrassP z h1).differentiableAt.hasDerivAt
      have d2 := (L.analyticOnNhd_derivWeierstrassP _ h2).differentiableAt.hasDerivAt
      rw [(d1.fun_sub (d2.comp_add_const z c)).deriv, deriv_wp' L h1, deriv_wp' L h2]
      simp only [Pi.mul_apply]
      ring)
  have hall := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (WeierstrassUniformisation.preconnected_compl hS)
    huS hz0
  have hc0 : (0 : ℂ) + c ∉ L.lattice := by simpa using hc
  refine WeierstrassUniformisation.not_eq_cont L (a1 0 hc0).continuousAt ?_
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z + c ∉ L.lattice :=
    (L.isClosed_lattice.preimage (f := fun z => z + c) (by fun_prop)).isOpen_compl.mem_nhds hc0
  filter_upwards [WeierstrassUniformisation.eventually_notMem L 0, mem_nhdsWithin_of_mem_nhds hev] with z h1 h2
  exact sub_eq_zero.1 (hall ((hm z).2 ⟨h1, h2⟩))

end PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement
