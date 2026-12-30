import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.PairFactorContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B)

theorem x0_ge (ρ ρ' : B.Form) (hr : 1 ≤ B.rank ρ) : -1 ≤ -2 / ((max (B.rank ρ) (B.rank ρ') : ℝ) ^ 2 + 1) := by
  have h1 : (1 : ℝ) ≤ max (B.rank ρ : ℝ) (B.rank ρ') := le_trans (by exact_mod_cast hr) (le_max_left _ _)
  rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
  nlinarith

theorem pairFactor_eq_entireRankinSelberg_mul_ite (hWD : W.DD = ArtinGalois.PW.DDc B W.S) {ρ ρ' : B.Form} (hr : 1 ≤ B.rank ρ) (hDE : IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ'))
    {z : ℂ} (hz : -2 / ((max (B.rank ρ) (B.rank ρ') : ℝ) ^ 2 + 1) < z.re) :
    W.DD ρ ρ' z = DEz W ρ ρ' z * (if ρ = ρ' then 1 / (z + 1) else 1) := by
  set x₀ : ℝ := -2 / ((max (B.rank ρ) (B.rank ρ') : ℝ) ^ 2 + 1)
  have hx₀ : -1 ≤ x₀ := x0_ge ρ ρ' hr
  set U : Set ℂ := {z | x₀ < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt x₀).isPreconnected
  set G' : ℂ → ℂ := fun z => DEz W ρ ρ' z * (if ρ = ρ' then 1 / (z + 1) else 1)
  have hne : ∀ w ∈ U, w + 1 ≠ 0 := fun w hw h0 => by
    have := congrArg Complex.re h0; simp at this; simp [U] at hw; linarith
  have aG' : AnalyticOnNhd ℂ G' U := by
    intro w hw
    refine AnalyticAt.mul ((hDE.1.differentiableOn.analyticOnNhd isOpen_univ) w (mem_univ _)) ?_
    split
    · exact analyticAt_const.div (analyticAt_id.add analyticAt_const) (hne w hw)
    · exact analyticAt_const
  have hG'v : ∀ w : ℂ, 0 < w.re → G' w = (if ρ = ρ' then w / (w + 1) else 1) *
      Places.D (Places.sh (Places.off W.S (B.dat ρ)) w) (Places.st (Places.off W.S (B.dat ρ'))) := by
    intro w hw
    have h1 := hDE.2 w hw
    simp only [G', h1]
    have hw1 : w + 1 ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp at this; linarith
    split
    · field_simp; rfl
    · simp; rfl
  have hex : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | x₀ < z.re} ∧ ∀ z : ℂ, 0 < z.re →
      G z = (if ρ = ρ' then z / (z + 1) else 1) *
        Places.D (Places.sh (Places.off W.S (B.dat ρ)) z) (Places.st (Places.off W.S (B.dat ρ'))) := ⟨G', aG', hG'v⟩
  have hDD : W.DD ρ ρ' = hex.choose := by
    funext w
    rw [hWD]
    unfold ArtinGalois.PW.DDc
    rw [dif_pos hex]
  have hx0 : x₀ < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have h1U : (1 : ℂ) ∈ U := by simp [U]; linarith
  have hev : hex.choose =ᶠ[𝓝 (1 : ℂ)] G' := by
    refine Filter.eventuallyEq_of_mem (isOpen_rightHalfPlane.mem_nhds (by simp)) fun w hw => ?_
    rw [hex.choose_spec.2 w hw, hG'v w hw]
  rw [hDD]
  exact hex.choose_spec.1.eqOn_of_preconnected_of_eventuallyEq aG' hUc h1U hev hz

theorem DL_eq_DEz_div_ee (hWD : W.DD = ArtinGalois.PW.DDc B W.S) {ρ ρ' : B.Form} (hr : 1 ≤ B.rank ρ) (hDE : IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ'))
    {z : ℂ} (hz : -2 / ((max (B.rank ρ) (B.rank ρ') : ℝ) ^ 2 + 1) < z.re) :
    W.DL ρ ρ' z = DEz W ρ ρ' z / ee ρ ρ' z := by
  have hz1 : z + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith [x0_ge ρ ρ' hr]
  unfold TowerWithFamilies.DL ee
  rw [pairFactor_eq_entireRankinSelberg_mul_ite W hWD hr hDE hz]
  split
  · by_cases h0 : z = 0
    · simp [h0]
    · field_simp
  · simp

end ArtinGaloisProofs.a12_s4
