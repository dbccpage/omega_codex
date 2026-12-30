import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PowerSumData
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4q
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem x0_ge (r : ℕ) (hr : 1 ≤ r) : (-1 : ℝ) ≤ -2 / ((r : ℝ) ^ 2 + 1) := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (2 : ℝ) ≤ (r : ℝ) ^ 2 + 1 := by nlinarith
  rw [le_div_iff₀ (by linarith)]; linarith

theorem continuedRankinSelberg_eq_ite_mul (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw)
    (π π' : (base T).Form) (g : ℂ → ℂ) (hg : IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g) (z : ℂ)
    (hz : -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) < z.re) :
    (worldOfWeightMass T Tw n gc D).DD π π' z = (if π = π' then (z + 1)⁻¹ else 1) * g z := by
  set x₀ : ℝ := -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) with hx₀
  have hr : 1 ≤ max ((base T).rank π) ((base T).rank π') := le_max_of_le_left π.out.1.pos
  have hx : (-1 : ℝ) ≤ x₀ := by
    have := x0_ge _ hr
    simpa [hx₀] using this
  set U : Set ℂ := {z | x₀ < z.re} with hU
  let G0 : ℂ → ℂ := fun z => (if π = π' then (z + 1)⁻¹ else 1) * g z
  have hne : ∀ w ∈ U, w + 1 ≠ 0 := by
    intro w hw h
    have : (w + 1).re = 0 := by rw [h]; simp
    simp at this; simp [hU] at hw; linarith
  have hG0 : AnalyticOnNhd ℂ G0 U := by
    intro w hw
    have hga : AnalyticAt ℂ g w := hg.1.analyticAt w
    by_cases h : π = π'
    · simp only [G0, h, if_true]
      exact ((analyticAt_id.add analyticAt_const).inv (hne w hw)).mul hga
    · simp only [G0, h, if_false]
      exact analyticAt_const.mul hga
  have hEq : ∀ w : ℂ, 0 < w.re → G0 w = (if π = π' then w / (w + 1) else 1) *
      Places.D (Places.sh (Places.off (W0 T Tw n gc).S ((base T).dat π)) w) (Places.st (Places.off (W0 T Tw n gc).S ((base T).dat π'))) := by
    intro w hw
    have h2 := hg.2 w hw
    simp only [G0, h2]
    by_cases h : π = π'
    · simp only [h, if_true]; rw [div_eq_mul_inv]; ring_nf; rfl
    · simp [h]
      rfl
  have hex : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | x₀ < z.re} ∧ ∀ z : ℂ, 0 < z.re →
      G z = (if π = π' then z / (z + 1) else 1) *
        Places.D (Places.sh (Places.off (W0 T Tw n gc).S ((base T).dat π)) z) (Places.st (Places.off (W0 T Tw n gc).S ((base T).dat π'))) :=
    ⟨G0, hG0, hEq⟩
  show DDc (base T) (W0 T Tw n gc).S π π' z = G0 z
  unfold DDc
  simp only [← hx₀]
  rw [dif_pos hex]
  have hc := hex.choose_spec
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt x₀).isPreconnected
  have hx1 : x₀ < 1 := by
    have hp : (0 : ℝ) < (max ((base T).rank π : ℝ) ((base T).rank π' : ℝ)) ^ 2 + 1 := by positivity
    have := div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hp
    rw [hx₀]; linarith
  have h1 : (1 : ℂ) ∈ U := by simp [hU]; linarith
  have hev : hex.choose =ᶠ[nhds (1 : ℂ)] G0 := by
    have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (by simp : (0:ℝ) < (1:ℂ).re)] with w hw
    rw [hc.2 w hw, hEq w hw]
  exact hc.1.eqOn_of_preconnected_of_eventuallyEq hG0 hpre h1 hev hz

end ArtinGaloisProofs.a4q
