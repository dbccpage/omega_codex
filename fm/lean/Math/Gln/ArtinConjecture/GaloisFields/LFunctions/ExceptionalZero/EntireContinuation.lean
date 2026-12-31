import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
open NumberField Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4e
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem half_open (x₀ : ℝ) : IsOpen {z : ℂ | x₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re

theorem continuedRankinSelberg_eq_ite_entire (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw)
    (π π' : (base T).Form) (g : ℂ → ℂ) (hg : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) π π' g)
    (hr : 1 ≤ (base T).rank π) (z : ℂ)
    (hz : -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) < z.re) :
    (worldOfWeightMass T Tw n gc D).DD π π' z = if π = π' then g z / (z + 1) else g z := by
  set x₀ : ℝ := -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) with hx₀
  have hm : (1 : ℝ) ≤ (max ((base T).rank π) ((base T).rank π') : ℝ) := by
    have : (1 : ℕ) ≤ max ((base T).rank π) ((base T).rank π') := le_trans hr (le_max_left _ _)
    exact_mod_cast this
  have hx1 : -1 ≤ x₀ := by
    rw [hx₀, le_div_iff₀ (by positivity)]
    nlinarith
  have hx0 : x₀ < 0 := by
    rw [hx₀]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hne : ∀ w : ℂ, x₀ < w.re → w + 1 ≠ 0 := by
    intro w hw h
    have := congrArg Complex.re h
    simp at this
    linarith
  set G : ℂ → ℂ := fun w => if π = π' then g w / (w + 1) else g w with hG
  have hgd : Differentiable ℂ g := hg.1
  have hGa : AnalyticOnNhd ℂ G {w | x₀ < w.re} := by
    have hop := half_open x₀
    refine DifferentiableOn.analyticOnNhd ?_ hop
    intro w hw
    by_cases h : π = π'
    · simp only [hG, h, if_true]
      exact ((hgd w).div ((differentiableAt_id.add_const 1)) (hne w hw)).differentiableWithinAt
    · simp only [hG, h, if_false]
      exact (hgd w).differentiableWithinAt
  have hGe : ∀ w : ℂ, 0 < w.re → G w = (if π = π' then w / (w + 1) else 1) *
      Places.D (Places.sh (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π)) w) (Places.st (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π'))) := by
    intro w hw
    have h2 := hg.2 w hw
    have hw1 : w + 1 ≠ 0 := hne w (by linarith)
    by_cases h : π = π'
    · simp only [hG, h, if_true] at h2 ⊢
      rw [h2]
      simp only [TowerWithFamilies.dat]
      field_simp
      rfl
    · simp only [hG, h, if_false] at h2 ⊢
      rw [h2, one_mul, one_mul]
      rfl
  have hex : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | x₀ < z.re} ∧ ∀ z : ℂ, 0 < z.re →
      G z = (if π = π' then z / (z + 1) else 1) *
        Places.D (Places.sh (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π)) z) (Places.st (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π'))) :=
    ⟨G, hGa, hGe⟩
  have hdd : (worldOfWeightMass T Tw n gc D).DD π π' z = hex.choose z := by
    show DDc (base T) (PlacesOfRealSubfield Tw) π π' z = _
    unfold DDc
    dsimp only
    exact dif_pos hex
  rw [hdd]
  have hU : IsPreconnected {w : ℂ | x₀ < w.re} := (convex_halfSpace_re_gt (r := x₀)).isPreconnected
  have h1 : (1 : ℂ) ∈ {w : ℂ | x₀ < w.re} := by simp; linarith
  have hev : hex.choose =ᶠ[𝓝 (1 : ℂ)] G := by
    have : {w : ℂ | 0 < w.re} ∈ 𝓝 (1 : ℂ) := (half_open 0).mem_nhds (by simp)
    filter_upwards [this] with w hw
    rw [hex.choose_spec.2 w hw, hGe w hw]
  have := hex.choose_spec.1.eqOn_of_preconnected_of_eventuallyEq hGa hU h1 hev hz
  rw [this]
end ArtinGaloisProofs.a4e
