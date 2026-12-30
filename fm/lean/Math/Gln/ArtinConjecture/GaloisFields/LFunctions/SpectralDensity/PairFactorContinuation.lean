import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.ConfigurationMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B)

theorem isEntireRankinSelbergExtension_choose {ρ ρ' : B.Form} (h : ∃ G, IsEntireRankinSelbergExtension W ρ ρ' G) : IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ') := by
  unfold DEz; rw [dif_pos h]; exact h.choose_spec

theorem isOpen_rightHalfPlane : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re

theorem isEntireRankinSelbergExtension_unique {ρ ρ' : B.Form} {G₁ G₂ : ℂ → ℂ} (h₁ : IsEntireRankinSelbergExtension W ρ ρ' G₁) (h₂ : IsEntireRankinSelbergExtension W ρ ρ' G₂) : G₁ = G₂ := by
  have a₁ : AnalyticOnNhd ℂ G₁ univ := h₁.1.differentiableOn.analyticOnNhd isOpen_univ
  have a₂ : AnalyticOnNhd ℂ G₂ univ := h₂.1.differentiableOn.analyticOnNhd isOpen_univ
  have hev : G₁ =ᶠ[𝓝 (1 : ℂ)] G₂ := by
    refine Filter.eventuallyEq_of_mem (isOpen_rightHalfPlane.mem_nhds (by simp)) fun z hz => ?_
    rw [h₁.2 z hz, h₂.2 z hz]
  funext z
  exact a₁.eqOn_of_preconnected_of_eventuallyEq a₂ isPreconnected_univ (mem_univ _) hev (mem_univ z)

theorem entireRankinSelberg_eq_of_extension {ρ ρ' : B.Form} {G : ℂ → ℂ} (h : IsEntireRankinSelbergExtension W ρ ρ' G) : DEz W ρ ρ' = G :=
  isEntireRankinSelbergExtension_unique W (isEntireRankinSelbergExtension_choose W ⟨G, h⟩) h

theorem entireRankinSelberg_eq_ite_mul_pairFactor {c : Consts} (h4 : W.A4 c) {ρ ρ' : B.Form} (hr : B.rank ρ ≤ c.R) (hr' : B.rank ρ' ≤ c.R)
    (hDE : IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ')) {z : ℂ} (hz : -c.ϑ < z.re) :
    DEz W ρ ρ' z = (if ρ = ρ' then z + 1 else 1) * W.DD ρ ρ' z := by
  set U : Set ℂ := {z | -c.ϑ < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (-c.ϑ)).isPreconnected
  have a₁ : AnalyticOnNhd ℂ (DEz W ρ ρ') U := hDE.1.differentiableOn.analyticOnNhd hU
  have aD : AnalyticOnNhd ℂ (W.DD ρ ρ') U := fun w hw => h4.hol ρ ρ' hr hr' w (show -c.ϑ ≤ w.re from le_of_lt hw)
  have a₂ : AnalyticOnNhd ℂ (fun w => (if ρ = ρ' then w + 1 else 1) * W.DD ρ ρ' w) U := by
    intro w hw
    refine AnalyticAt.mul ?_ (aD w hw)
    split
    · exact analyticAt_id.add analyticAt_const
    · exact analyticAt_const
  have h1 : (1 : ℂ) ∈ U := by simp [U]; linarith [ArtinGaloisProofs.A6Symm.theta_pos c]
  have hev : DEz W ρ ρ' =ᶠ[𝓝 (1 : ℂ)] fun w => (if ρ = ρ' then w + 1 else 1) * W.DD ρ ρ' w := by
    refine Filter.eventuallyEq_of_mem (isOpen_rightHalfPlane.mem_nhds (by simp)) fun w hw => ?_
    have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
    have e1 := hDE.2 w hw
    have e2 := h4.eq ρ ρ' hr hr' w hw
    unfold TowerWithFamilies.DL at e2
    rw [e1, ← e2]
    split
    · field_simp
    · ring
  exact a₁.eqOn_of_preconnected_of_eventuallyEq a₂ hUc h1 hev hz

theorem DD_mul_I_ne_zero {c : Consts} (h4 : W.A4 c) {ρ ρ' : B.Form} (hr : B.rank ρ ≤ c.R) (hr' : B.rank ρ' ≤ c.R) (s : ℝ) :
    W.DD ρ ρ' (s * I) ≠ 0 := by
  obtain ⟨K, hK, hb⟩ := h4.brumleyBound₂
  have h := hb ρ ρ' hr hr' s
  have c1 := (h4.rank ρ).2
  have c2 := (h4.rank ρ').2
  have hpos : 0 < K * (B.cond ρ * B.cond ρ' * (1 + |s|)) ^ (-c.C) :=
    mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  intro h0
  rw [h0, norm_zero] at h
  linarith

theorem entireRankinSelberg_ne_zero_imaginaryAxis {c : Consts} (h4 : W.A4 c) {ρ ρ' : B.Form} (hr : B.rank ρ ≤ c.R) (hr' : B.rank ρ' ≤ c.R)
    (hDE : IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ')) (s : ℝ) : DEz W ρ ρ' (s * I) ≠ 0 := by
  rw [entireRankinSelberg_eq_ite_mul_pairFactor W h4 hr hr' hDE (by simp; exact ArtinGaloisProofs.A6Symm.theta_pos c)]
  refine mul_ne_zero ?_ (DD_mul_I_ne_zero W h4 hr hr' s)
  split
  · intro h0; have := congrArg Complex.re h0; simp at this
  · exact one_ne_zero

theorem Res_ne {c : Consts} (h4 : W.A4 c) {ρ : B.Form} (hr : B.rank ρ ≤ c.R) : (W.Res ρ : ℂ) ≠ 0 := by
  have h := DD_mul_I_ne_zero W h4 hr hr 0
  simp only [Complex.ofReal_zero, zero_mul] at h
  unfold TowerWithFamilies.Res
  exact_mod_cast norm_ne_zero_iff.2 h

end ArtinGaloisProofs.a12_s4
