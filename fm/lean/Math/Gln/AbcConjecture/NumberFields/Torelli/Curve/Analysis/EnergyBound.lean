import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HolomorphicFormEnergyBound

private theorem energyBound [UptoHyper] : EnergyBound := by
  intro S ν hP hν hν0 u hu
  obtain ⟨h, hh, rfl⟩ := hP ν hν hν0
  rw [Surf.energy_lap hh]
  set a := S.del 0 h
  have ha1 : ∀ P, S.SurfaceContDiffAt 1 1 0 a P := fun P => (hh P).del.surfaceContDiffAt_of_smoothAt 1
  have hparts := Surf.integral_mul_delBar (p := 0) hu (b := a) (by simpa using ha1)
  simp only [sub_zero] at hparts
  show ‖S.int fun P => u P * S.delBar₂ 1 a P‖ ^ 2 ≤ _
  rw [hparts, norm_neg]
  have hu0 : ∀ P, S.SurfaceContDiffAt 0 0 1 (S.delBar₂ 0 u) P := fun P => (hu P).delBar_surfaceContDiffAt
  have ha0 : ∀ P, S.SurfaceContDiffAt 0 1 0 a P := fun P => (ha1 P).of_le (Nat.zero_le 1)
  have hi1 : S.AreaIntegrable fun P => S.delBar₂ 0 u P * conj (S.delBar₂ 0 u P) := by
    refine Surf.areaIntegrable_of_surfaceContDiffAt fun P => ?_
    have := (hu0 P).mul (hu0 P).conj
    rwa [zero_add, add_zero] at this
  have hi2 : S.AreaIntegrable fun P => conj (a P) * conj (conj (a P)) := by
    refine Surf.areaIntegrable_of_surfaceContDiffAt fun P => ?_
    have := (ha0 P).conj.mul (ha0 P).conj.conj
    rwa [zero_add, add_zero] at this
  have hs := Surf.schwarz hi1 hi2
  have hn : S.nsq (fun P => conj (a P)) = S.nsq a := by
    show (S.int fun P => conj (a P) * conj (conj (a P))).re = (S.int fun P => a P * conj (a P)).re
    congr 2
    funext P
    rw [Complex.conj_conj, mul_comm]
  rw [hn] at hs
  simpa only [Complex.conj_conj] using hs

private theorem eq_zero_of_form_eq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {c : Curve Λ} (hmin : c.Minimal) {u : W}
    (h : ∀ P, c.form u P = 0) : u = 0 := by
  have h1 := hmin u u
  have h2 : c.gram u u = 0 := by
    unfold Curve.gram
    simp only [h, zero_mul]
    exact Surf.int_zero
  rw [h2] at h1
  exact inner_self_eq_zero.mp h1.symm

private theorem eventually_eq_of_conj_eq {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hr : ∀ᶠ z in 𝓝 z₀, conj (g z) = g z) : ∀ᶠ z in 𝓝 z₀, g z = g z₀ := by
  rcases hg.eventually_constant_or_nhds_le_map_nhds with h | h
  · exact h
  exfalso
  have h1 : ∀ᶠ y in 𝓝 (g z₀), conj y = y := h hr
  have ht : Tendsto (fun t : ℝ => g z₀ + t * I) (𝓝 0) (𝓝 (g z₀)) := by
    have : Continuous (fun t : ℝ => g z₀ + t * I) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (ht.eventually h1)
  have h0 := hball (y := 0) (by simpa using hε)
  obtain ⟨t, ht0, htε⟩ : ∃ t : ℝ, 0 < t ∧ t < ε := ⟨ε / 2, by linarith, by linarith⟩
  have h2 := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
  have h3 := congrArg im h0
  have h4 := congrArg im h2
  simp at h3 h4
  linarith

end HolomorphicFormEnergyBound

namespace HolomorphicFormEnergyBound

private theorem seesForm [UptoHyper] : SeesForm := by
  intro W _ _ _ Λ _ c v w hmin hvw hv hw
  by_contra hcon
  push Not at hcon
  obtain ⟨P₀, hP₀⟩ : ∃ P, c.form w P ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hw (eq_zero_of_form_eq_zero hmin h0)
  have hD : AnalyticAt ℂ (deriv (c.lf P₀)) (c.pt P₀) := (c.an P₀).deriv
  have hA : AnalyticAt ℂ (fun z => ⟪v, deriv (c.lf P₀) z⟫_ℂ) (c.pt P₀) :=
    ((innerSL ℂ v).analyticAt _).comp hD
  have hB : AnalyticAt ℂ (fun z => ⟪w, deriv (c.lf P₀) z⟫_ℂ) (c.pt P₀) :=
    ((innerSL ℂ w).analyticAt _).comp hD
  have hB0 : ⟪w, deriv (c.lf P₀) (c.pt P₀)⟫_ℂ ≠ 0 := hP₀
  have hBne : ∀ᶠ z in 𝓝 (c.pt P₀), ⟪w, deriv (c.lf P₀) z⟫_ℂ ≠ 0 :=
    hB.continuousAt.eventually_ne hB0
  have hreal : ∀ᶠ z in 𝓝 (c.pt P₀), ⟪v, deriv (c.lf P₀) z⟫_ℂ * conj ⟪w, deriv (c.lf P₀) z⟫_ℂ =
      ⟪w, deriv (c.lf P₀) z⟫_ℂ * conj ⟪v, deriv (c.lf P₀) z⟫_ℂ := by
    filter_upwards [c.curve_chartCoeff_form v P₀, c.curve_chartCoeff_form w P₀] with z hvz hwz
    rw [← hvz, ← hwz]
    simp only [Surf.rd, Surf.pull, zpow_one, zpow_zero, mul_one, map_mul]
    linear_combination (c.jac (c.loc P₀) z * conj (c.jac (c.loc P₀) z)) * hcon (c.loc P₀ z)
  have hg : AnalyticAt ℂ (fun z => ⟪v, deriv (c.lf P₀) z⟫_ℂ / ⟪w, deriv (c.lf P₀) z⟫_ℂ) (c.pt P₀) :=
    hA.div hB hB0
  have hgr : ∀ᶠ z in 𝓝 (c.pt P₀), conj (⟪v, deriv (c.lf P₀) z⟫_ℂ / ⟪w, deriv (c.lf P₀) z⟫_ℂ) =
      ⟪v, deriv (c.lf P₀) z⟫_ℂ / ⟪w, deriv (c.lf P₀) z⟫_ℂ := by
    filter_upwards [hreal, hBne] with z hz hz0
    rw [map_div₀, div_eq_div_iff ((map_ne_zero _).mpr hz0) hz0]
    linear_combination -hz
  have hconst := eventually_eq_of_conj_eq hg hgr
  set l := ⟪v, deriv (c.lf P₀) (c.pt P₀)⟫_ℂ / ⟪w, deriv (c.lf P₀) (c.pt P₀)⟫_ℂ
  set u := v - conj l • w with hu_def
  have hloc : ∀ P, ∀ᶠ z in 𝓝 (c.pt P),
      (c.form u (c.loc P z) = 0 ↔ ⟪u, deriv (c.lf P) z⟫_ℂ = 0) := by
    intro P
    have htg : (chartAt ℂ P).target ∈ 𝓝 (c.pt P) :=
      (chartAt ℂ P).open_target.mem_nhds (Surf.pt_mem (S := c.toSurf) P)
    filter_upwards [c.curve_chartCoeff_form u P, htg] with z hz hzt
    rw [← hz]
    simp only [Surf.rd, Surf.pull, zpow_one, zpow_zero, mul_one]
    rw [mul_eq_zero, or_iff_left ((Surf.param_loc (S := c.toSurf) P).jac_ne hzt)]
  have hT := Surf.finite_or_univ (S := c.toSurf) (T := {P | c.form u P = 0})
    fun P => ⟨fun z => ⟪u, deriv (c.lf P) z⟫_ℂ, ((innerSL ℂ u).analyticAt _).comp (c.an P).deriv,
      hloc P⟩
  have hnear : {P | c.form u P = 0} ∈ 𝓝 P₀ := by
    rw [← Surf.map_loc_nhds (S := c.toSurf) P₀, Filter.mem_map]
    filter_upwards [hloc P₀, hconst, hBne] with z hz hz1 hz2
    show c.form u (c.loc P₀ z) = 0
    rw [hz, hu_def, inner_sub_left, inner_smul_left, Complex.conj_conj, ← hz1,
      div_mul_cancel₀ _ hz2, sub_self]
  have hall : {P | c.form u P = 0} = univ := by
    refine hT.resolve_left fun hfin => ?_
    have hc : {P | c.form u P = 0}ᶜ ∈ 𝓝[≠] P₀ :=
      Surf.nhdsNE_le_cofinite (S := c.toSurf) P₀ hfin.compl_mem_cofinite
    obtain ⟨P, hP⟩ := Filter.nonempty_of_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hnear) hc)
    exact hP.2 hP.1
  have hu0 : u = 0 := eq_zero_of_form_eq_zero hmin fun P => by
    have hP : P ∈ {P | c.form u P = 0} := hall ▸ mem_univ P
    exact hP
  have hv' : v = conj l • w := sub_eq_zero.mp hu0
  have hl : l * ⟪w, w⟫_ℂ = 0 := by
    rw [hv', inner_smul_left, Complex.conj_conj] at hvw
    exact hvw
  have hl0 : l = 0 := (mul_eq_zero.mp hl).resolve_right (inner_self_ne_zero.mpr hw)
  exact hv (by rw [hv', hl0, map_zero, zero_smul])

end HolomorphicFormEnergyBound

open HolomorphicFormEnergyBound in
theorem energyBoundLemmas_holds : EnergyBoundLemmasOf := by
  intro _
  exact ⟨energyBound, seesForm⟩

end AbcNumberFields.Torelli
