import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.Families
set_option autoImplicit false
open NumberField Filter Complex Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EdgeLowerBound
open ArtinGalois.AW ArtinGalois.AW.Places

theorem continuationOnEdge_eq_ite (B : Base) (S : Finset B.V) (π π' : B.Form) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgD : ∀ z : ℂ, 0 < z.re → g z = (if π = π' then z else 1) *
      D (sh (off S (B.dat π)) z) (st (off S (B.dat π'))))
    (hr : 1 ≤ B.rank π) (z : ℂ) (hz : 0 ≤ z.re) :
    ArtinGalois.PW.DDc B S π π' z = if π = π' then g z / (z + 1) else g z := by
  set x₀ : ℝ := -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) with hx₀
  have hm : (1 : ℝ) ≤ (max (B.rank π) (B.rank π') : ℝ) := by
    exact_mod_cast le_trans hr (le_max_left _ _)
  have hden : (2 : ℝ) ≤ (max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1 := by nlinarith
  have hx1 : -1 ≤ x₀ := by
    rw [hx₀, le_div_iff₀ (by linarith)]; nlinarith
  have hx0 : x₀ < 0 := by
    rw [hx₀]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  set G : ℂ → ℂ := fun z => if π = π' then g z / (z + 1) else g z with hGdef
  have hGa : AnalyticOnNhd ℂ G {z | x₀ < z.re} := by
    intro w hw
    have hw' : w + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      have : x₀ < -1 := by simp only [Set.mem_ofPred_eq] at hw; linarith
      linarith
    by_cases h : π = π'
    · simp only [hGdef, h, if_true]
      exact (hg.analyticAt w).div (analyticAt_id.add analyticAt_const) hw'
    · simp only [hGdef, h, if_false]
      exact hg.analyticAt w
  have hGD : ∀ z : ℂ, 0 < z.re → G z = (if π = π' then z / (z + 1) else 1) *
      D (sh (off S (B.dat π)) z) (st (off S (B.dat π'))) := by
    intro z hz
    by_cases h : π = π'
    · simp only [hGdef, h, if_true]
      have := hgD z hz
      simp only [h, if_true] at this
      rw [this]; ring
    · simp only [hGdef, h, if_false]
      have := hgD z hz
      simp only [h, if_false] at this
      exact this
  have hEx : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | x₀ < z.re} ∧ ∀ z : ℂ, 0 < z.re →
      G z = (if π = π' then z / (z + 1) else 1) *
        D (sh (off S (B.dat π)) z) (st (off S (B.dat π'))) := ⟨G, hGa, hGD⟩
  have key : ArtinGalois.PW.DDc B S π π' z = hEx.choose z := by
    unfold ArtinGalois.PW.DDc
    simp only [← hx₀]
    rw [dif_pos hEx]
  rw [key]
  have hU : IsPreconnected {z : ℂ | x₀ < z.re} := (convex_halfSpace_re_gt x₀).isPreconnected
  have h1 : (1 : ℂ) ∈ {z : ℂ | x₀ < z.re} := by simp; linarith
  have hev : hEx.choose =ᶠ[𝓝 (1 : ℂ)] G := by
    have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})] with w hw
    rw [hEx.choose_spec.2 w hw, hGD w hw]
  have heq := hEx.choose_spec.1.eqOn_of_preconnected_of_eventuallyEq hGa hU h1 hev
  have hzU : z ∈ {z : ℂ | x₀ < z.re} := by simp only [Set.mem_ofPred_eq]; linarith
  exact heq hzU

end ArtinGaloisProofs.EdgeLowerBound
