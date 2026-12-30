import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.PlaneCubicComplement.WeierstrassUniformisation

namespace PadicSections.GrothendieckTeichmullerTheory.R

open Set Filter Topology PeriodPair PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement

private theorem lattice_le_of_g2_eq_of_g3_eq (L L' : PeriodPair) (h2 : L.g₂ = L'.g₂) (h3 : L.g₃ = L'.g₃) :
    L.lattice ≤ L'.lattice := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ L.lattice := ⟨_, L.ω₁_div_two_notMem_lattice⟩
  obtain ⟨u', hu', h, h'⟩ := wp_surj L' (x := ℘[L] u) (y := ℘'[L] u)
    (by rw [← h2, ← h3]; exact L.derivWeierstrassP_sq u hu)
  obtain ⟨c, rfl⟩ : ∃ c, u' = u + c := ⟨u' - u, by ring⟩
  let S : Set ℂ := (L.lattice : Set ℂ) ∪ (fun z => z + c) ⁻¹' (L'.lattice : Set ℂ)
  have hS : S.Countable := (WeierstrassUniformisation.countable_lattice L).union
    ((WeierstrassUniformisation.countable_lattice L').preimage (add_left_injective c))
  have hcl : IsClosed S := L.isClosed_lattice.union (L'.isClosed_lattice.preimage (by fun_prop))
  have hm : ∀ z, z ∈ Sᶜ ↔ z ∉ L.lattice ∧ z + c ∉ L'.lattice := fun z => by
    simp [S]
  have huS : u ∈ Sᶜ := (hm u).2 ⟨hu, hu'⟩
  have a1 : ∀ d z, z + d ∉ L'.lattice → AnalyticAt ℂ (fun w => ℘[L'] (w + d)) z := fun d z hz =>
    AnalyticAt.comp (f := fun w => w + d) (L'.analyticOnNhd_weierstrassP _ hz) (by fun_prop)
  have a2 : ∀ z, z + c ∉ L'.lattice → AnalyticAt ℂ (fun w => ℘'[L'] (w + c)) z := fun z hz =>
    AnalyticAt.comp (f := fun w => w + c) (L'.analyticOnNhd_derivWeierstrassP _ hz) (by fun_prop)
  have hA : AnalyticOnNhd ℂ (fun z => ℘[L] z - ℘[L'] (z + c)) Sᶜ := fun z hz =>
    (L.analyticOnNhd_weierstrassP z ((hm z).1 hz).1).sub (a1 c z ((hm z).1 hz).2)
  have hz0 := WeierstrassUniformisation.eventually_eq_zero_of_linear_ode (f := fun z => ℘[L] z - ℘[L'] (z + c))
    (g := fun z => ℘'[L] z - ℘'[L'] (z + c)) (h := fun z => 6 * (℘[L] z + ℘[L'] (z + c))) (a := u)
    (hA u huS) ((L.analyticOnNhd_derivWeierstrassP u hu).sub (a2 u hu'))
    (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP u hu).add (a1 c u hu')))
    (sub_eq_zero.2 h.symm) (sub_eq_zero.2 h'.symm) (by
      filter_upwards [hcl.isOpen_compl.mem_nhds huS] with z hz
      obtain ⟨h1, h4⟩ := (hm z).1 hz
      exact ((WeierstrassUniformisation.hasDerivAt_wp L h1).fun_sub
        ((WeierstrassUniformisation.hasDerivAt_wp L' h4).comp_add_const z c)).deriv) (by
      filter_upwards [hcl.isOpen_compl.mem_nhds huS] with z hz
      obtain ⟨h1, h4⟩ := (hm z).1 hz
      have d1 := (L.analyticOnNhd_derivWeierstrassP z h1).differentiableAt.hasDerivAt
      have d2 := (L'.analyticOnNhd_derivWeierstrassP _ h4).differentiableAt.hasDerivAt
      rw [(d1.fun_sub (d2.comp_add_const z c)).deriv, deriv_wp' L h1, deriv_wp' L' h4, h2]
      simp only [Pi.mul_apply]
      ring)
  have hall := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (WeierstrassUniformisation.preconnected_compl hS)
    huS hz0
  have key : ∀ l ∈ L.lattice, l + c ∈ L'.lattice := by
    intro l hl
    by_contra hc
    have hc0 : (0 : ℂ) + (l + c) ∉ L'.lattice := by simpa using hc
    refine WeierstrassUniformisation.not_eq_cont L (a1 (l + c) 0 hc0).continuousAt ?_
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z + (l + c) ∉ L'.lattice :=
      (L'.isClosed_lattice.preimage (f := fun z => z + (l + c))
        (by fun_prop)).isOpen_compl.mem_nhds hc0
    filter_upwards [WeierstrassUniformisation.eventually_notMem L 0, mem_nhdsWithin_of_mem_nhds hev] with z h1 h4
    rw [← add_assoc] at h4 ⊢
    rw [← L.weierstrassP_add_coe z ⟨l, hl⟩]
    exact sub_eq_zero.1 (hall ((hm (z + l)).2
      ⟨fun hz => h1 ((Submodule.add_mem_iff_left _ hl).1 hz), h4⟩))
  have hc : c ∈ L'.lattice := by simpa using key 0 (zero_mem _)
  exact fun l hl => (Submodule.add_mem_iff_left _ hc).1 (key l hl)

theorem lattice_eq_of_g (L L' : PeriodPair) (h2 : L.g₂ = L'.g₂) (h3 : L.g₃ = L'.g₃) :
    L.lattice = L'.lattice :=
  le_antisymm (lattice_le_of_g2_eq_of_g3_eq L L' h2 h3) (lattice_le_of_g2_eq_of_g3_eq L' L h2.symm h3.symm)

end PadicSections.GrothendieckTeichmullerTheory.R
