import Gln.ArtinConjecture.GaloisFields.Parts.Part08
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem pairSeriesContinuation_eq (B : Base) (S : Finset B.V) (π π' : B.Form) (G₀ : ℂ → ℂ)
    (hGa : AnalyticOnNhd ℂ G₀ {w | -2 / (max ((B.rank π : ℕ) : ℝ) ((B.rank π' : ℕ) : ℝ) ^ 2 + 1) < w.re})
    (hGe : ∀ w : ℂ, 0 < w.re → G₀ w = (if π = π' then w / (w + 1) else 1) *
      Places.D (Places.sh (Places.off S (B.dat π)) w) (Places.st (Places.off S (B.dat π'))))
    (z : ℂ) (hz : -2 / (max ((B.rank π : ℕ) : ℝ) ((B.rank π' : ℕ) : ℝ) ^ 2 + 1) < z.re) :
    ArtinGalois.PW.DDc B S π π' z = G₀ z := by
  unfold ArtinGalois.PW.DDc
  dsimp only
  rw [dif_pos ⟨G₀, hGa, hGe⟩]
  set x₀ := -2 / (max ((B.rank π : ℕ) : ℝ) ((B.rank π' : ℕ) : ℝ) ^ 2 + 1)
  have hex : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {w | x₀ < w.re} ∧ ∀ w : ℂ, 0 < w.re →
      G w = (if π = π' then w / (w + 1) else 1) *
        Places.D (Places.sh (Places.off S (B.dat π)) w) (Places.st (Places.off S (B.dat π'))) := ⟨G₀, hGa, hGe⟩
  have hU : IsPreconnected {w : ℂ | x₀ < w.re} := (convex_halfSpace_re_gt x₀).isPreconnected
  have hx0 : x₀ < 0 := by
    show -2 / _ < (0 : ℝ); apply div_neg_of_neg_of_pos (by norm_num); positivity
  have h1U : (1 : ℂ) ∈ {w : ℂ | x₀ < w.re} := by simp; linarith
  have hev : hex.choose =ᶠ[𝓝 (1 : ℂ)] G₀ := by
    have hop : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hop.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with w hw
    exact (hex.choose_spec.2 w hw).trans (hGe w hw).symm
  exact hex.choose_spec.1.eqOn_of_preconnected_of_eventuallyEq hGa hU h1U hev hz

theorem normalized_pairSeries_eq_ite (R : ℕ) (π π' : (ArtinGalois.PW.base T).Form) (hR : (ArtinGalois.PW.base T).rank π ≤ R ∧ (ArtinGalois.PW.base T).rank π' ≤ R)
    (h1 : 1 ≤ (ArtinGalois.PW.base T).rank π ∧ 1 ≤ (ArtinGalois.PW.base T).rank π') (g : ℂ → ℂ) (hg : IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g)
    (z : ℂ) (hz : -2 / ((R : ℝ) ^ 2 + 1) < z.re) :
    (W0 T Tw n gc).DD π π' z = if π = π' then g z / (z + 1) else g z := by
  set x₀ : ℝ := -2 / (max (((ArtinGalois.PW.base T).rank π : ℕ) : ℝ) (((ArtinGalois.PW.base T).rank π' : ℕ) : ℝ) ^ 2 + 1)
    with hx₀
  have hm1 : (1 : ℝ) ≤ max (((ArtinGalois.PW.base T).rank π : ℕ) : ℝ) (((ArtinGalois.PW.base T).rank π' : ℕ) : ℝ) :=
    le_max_of_le_left (by exact_mod_cast h1.1)
  have hmR : max (((ArtinGalois.PW.base T).rank π : ℕ) : ℝ) (((ArtinGalois.PW.base T).rank π' : ℕ) : ℝ) ≤ R :=
    max_le (by exact_mod_cast hR.1) (by exact_mod_cast hR.2)
  have hx₀1 : -1 ≤ x₀ := by
    rw [hx₀, le_div_iff₀ (by positivity)]; nlinarith
  have hzx : x₀ < z.re := by
    refine lt_of_le_of_lt ?_ hz
    rw [hx₀, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set G₀ : ℂ → ℂ := fun w => if π = π' then g w / (w + 1) else g w with hG₀
  have hne : ∀ w : ℂ, x₀ < w.re → w + 1 ≠ 0 := fun w hw h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hGa : AnalyticOnNhd ℂ G₀ {w | x₀ < w.re} := by
    intro w hw
    have hga : AnalyticAt ℂ g w := hg.1.analyticAt w
    by_cases hp : π = π'
    · simp only [hG₀, hp, if_true]
      exact hga.div (analyticAt_id.add analyticAt_const) (hne w hw)
    · simp only [hG₀, hp, if_false]; exact hga
  have hGe : ∀ w : ℂ, 0 < w.re → G₀ w = (if π = π' then w / (w + 1) else 1) *
      Places.D (Places.sh ((W0 T Tw n gc).dat π) w) (Places.st ((W0 T Tw n gc).dat π')) := by
    intro w hw
    have := hg.2 w hw
    simp only [hG₀]
    by_cases hp : π = π'
    · simp only [hp, if_true] at this ⊢; rw [this]; ring
    · simp only [hp, if_false] at this ⊢; rw [this]
  exact pairSeriesContinuation_eq (ArtinGalois.PW.base T) (ArtinGalois.PW.PlacesOfRealSubfield Tw) π π' G₀ hGa hGe z hzx

theorem norm_DL_le_norm_mul_one_add_inv (R : ℕ) (π π' : (ArtinGalois.PW.base T).Form) (hR : (ArtinGalois.PW.base T).rank π ≤ R ∧ (ArtinGalois.PW.base T).rank π' ≤ R)
    (h1 : 1 ≤ (ArtinGalois.PW.base T).rank π ∧ 1 ≤ (ArtinGalois.PW.base T).rank π') (g : ℂ → ℂ) (hg : IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g)
    (z : ℂ) (hz : -2 / ((R : ℝ) ^ 2 + 1) < z.re) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hzδ : δ₀ ≤ ‖z‖) :
    ‖(W0 T Tw n gc).DL π π' z‖ ≤ ‖g z‖ * (1 + δ₀⁻¹) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast le_trans h1.1 hR.1
  have hz1 : z + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
    have : -2 / ((R : ℝ) ^ 2 + 1) ≥ -1 := by rw [ge_iff_le, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hzδ; linarith
  have hgn : 0 ≤ ‖g z‖ := norm_nonneg _
  unfold TowerWithFamilies.DL
  rw [normalized_pairSeries_eq_ite T Tw n gc R π π' hR h1 g hg z hz]
  by_cases hp : π = π'
  · simp only [hp, if_true]
    rw [show g z / (z + 1) * (z + 1) / z = g z / z by field_simp, norm_div]
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ (1 + δ₀⁻¹) * ‖z‖ := by
      have : δ₀⁻¹ * ‖z‖ ≥ 1 := by rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ hδ₀]; linarith
      nlinarith [norm_nonneg z]
    nlinarith
  · simp only [hp, if_false]
    have : (0 : ℝ) ≤ δ₀⁻¹ := by positivity
    nlinarith

theorem norm_inv_DL_le_inv_norm_DD (π π' : (ArtinGalois.PW.base T).Form) (t : ℝ) :
    ‖((W0 T Tw n gc).DL π π' (t * I))⁻¹‖ ≤ ‖(W0 T Tw n gc).DD π π' (t * I)‖⁻¹ := by
  unfold TowerWithFamilies.DL
  by_cases hp : π = π'
  · simp only [hp, if_true]
    rw [norm_inv, norm_div, norm_mul]
    have hz1 : ‖(t : ℂ) * I‖ ≤ ‖(t : ℂ) * I + 1‖ := by
      rw [show (t : ℂ) * I + 1 = ⟨1, t⟩ by apply Complex.ext <;> simp, show (t : ℂ) * I = ⟨0, t⟩ by
        apply Complex.ext <;> simp]
      rw [Complex.norm_def, Complex.norm_def]
      apply Real.sqrt_le_sqrt
      simp [Complex.normSq_apply]
    have hz1p : 0 < ‖(t : ℂ) * I + 1‖ := by
      rw [norm_pos_iff]; intro h; have := congrArg Complex.re h; simp at this
    by_cases hD : ‖(W0 T Tw n gc).DD π' π' (t * I)‖ = 0
    · rw [hD]; simp
    by_cases hzn : ‖(t : ℂ) * I‖ = 0
    · rw [hzn]; simp
    rw [inv_le_inv₀ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    have hDp : 0 < ‖(W0 T Tw n gc).DD π' π' (t * I)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD)
    calc ‖(W0 T Tw n gc).DD π' π' (t * I)‖ * ‖(t : ℂ) * I‖
        ≤ ‖(W0 T Tw n gc).DD π' π' (t * I)‖ * ‖(t : ℂ) * I + 1‖ := mul_le_mul_of_nonneg_left hz1 hDp.le
      _ = _ := rfl
  · simp only [hp, if_false]; rw [norm_inv]
end
end ArtinGaloisProofs.a12_fin5z
