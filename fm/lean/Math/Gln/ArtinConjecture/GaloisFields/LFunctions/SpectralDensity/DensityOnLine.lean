import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.RegulatedLineShift
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B)

theorem isAs_choose (c : ℤˣ) (ρ : B.Form) (h : ∃ G, IsAs W c ρ G) : IsAs W c ρ (AsC W c ρ) := by
  unfold AsC; rw [dif_pos h]; exact h.choose_spec

theorem g_gam (ρ : B.Form) (γ : ℂ → ℂ) (θ M' : ℝ) (hθ : 0 < θ) (hθM : θ ≤ M')
    (hθr : θ ≤ 1 / ((B.rank (B.star ρ) : ℝ) ^ 2 + 1)) (g : ℂ → ℂ)
    (hgd : DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < M'})
    (hg : ∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * γ u * Apm 1 (sh (W.dat (B.star ρ)) (-u)))
    (hγ : DifferentiableOn ℂ γ {u | u.re < θ}) (hAs : IsAs W 1 (B.star ρ) (AsC W 1 (B.star ρ)))
    (s : ℂ) (hs0 : 0 < s.re) (hsθ : s.re < θ) :
    g s / s = γ s * (AsC W 1 (B.star ρ) (-s) / (-s)) := by
  set U : Set ℂ := {u | -2 < u.re ∧ u.re < θ}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U := ((convex_halfSpace_re_gt (-2)).inter (convex_halfSpace_re_lt θ)).isPreconnected
  set h : ℂ → ℂ := fun u => -(γ u * AsC W 1 (B.star ρ) (-u))
  have ag : AnalyticOnNhd ℂ g U := by
    refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) hU
    exact (hgd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const) |>.mem_nhds ⟨show -2 < u.re from hu.1, show u.re < M' by have := hu.2; linarith⟩)).differentiableWithinAt
  have ah : AnalyticOnNhd ℂ h U := by
    refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) hU
    refine (DifferentiableAt.neg (DifferentiableAt.mul ?_ ?_)).differentiableWithinAt
    · exact hγ.differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hu.2)
    · refine ((hAs.1 (-u) ?_).differentiableAt).comp u differentiableAt_id.neg
      show -1 / ((B.rank (B.star ρ) : ℝ) ^ 2 + 1) < (-u).re
      simp only [Complex.neg_re]
      have := hu.2
      rw [neg_div]; linarith
  have h1 : (-1 : ℂ) ∈ U := by simp [U]; linarith
  have hev : g =ᶠ[𝓝 (-1 : ℂ)] h := by
    have ho : IsOpen {u : ℂ | -2 < u.re ∧ u.re < -1 / 2} := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
    refine Filter.eventuallyEq_of_mem (ho.mem_nhds (by norm_num)) fun u hu => ?_
    have hu0 : u ≠ 0 := fun h0 => by have := hu.2; rw [h0] at this; norm_num at this
    have hA := hAs.2 (-u) (by simp; linarith [hu.2])
    simp only [h]
    rw [hg u hu.1 hu.2, hA]
    ring
  have heq := ag.eqOn_of_preconnected_of_eventuallyEq ah hUc h1 hev ⟨by linarith, hsθ⟩
  have hs : s ≠ 0 := fun h0 => by rw [h0] at hs0; simp at hs0
  rw [heq]
  simp only [h]
  field_simp

theorem continuedPairFactor_eq_pairFactor (hWD : W.DD = ArtinGalois.PW.DDc B W.S) (ρ ρ' : B.Form) (hr1 : 1 ≤ B.rank ρ) (hr1' : 1 ≤ B.rank ρ')
    (hrs : 1 ≤ B.rank (B.star ρ))
    (hDE1 : IsEntireRankinSelbergExtension W (B.star ρ) ρ' (DEz W (B.star ρ) ρ')) (hDE2 : IsEntireRankinSelbergExtension W ρ (B.star ρ') (DEz W ρ (B.star ρ')))
    (hDE3 : IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ')) (hDE4 : IsEntireRankinSelbergExtension W ρ' ρ (DEz W ρ' ρ)) (s s' : ℂ)
    (h1 : -2 / ((max (B.rank (B.star ρ) : ℝ) (B.rank ρ')) ^ 2 + 1) < (-s - s').re)
    (h2 : -2 / ((max (B.rank ρ : ℝ) (B.rank (B.star ρ'))) ^ 2 + 1) < (s + s').re)
    (h3 : -2 / ((max (B.rank ρ : ℝ) (B.rank ρ')) ^ 2 + 1) < (s - s').re)
    (h4 : -2 / ((max (B.rank ρ' : ℝ) (B.rank ρ)) ^ 2 + 1) < (s' - s).re) :
    pfE W (ρ, s) (ρ', s') = W.pf 0 (ρ, s) (ρ', s') := by
  unfold pfE TowerWithFamilies.pf
  simp only [zero_sub, zero_add]
  rw [show -s - s' = -s - s' from rfl, DE_eq_DEz_div_ee, DE_eq_DEz_div_ee, DE_eq_DEz_div_ee, DE_eq_DEz_div_ee, DL_eq_DEz_div_ee W hWD hrs hDE1 h1, DL_eq_DEz_div_ee W hWD hr1 hDE2 h2,
    DL_eq_DEz_div_ee W hWD hr1 hDE3 h3, DL_eq_DEz_div_ee W hWD hr1' hDE4 h4]

end ArtinGaloisProofs.a12_s4
