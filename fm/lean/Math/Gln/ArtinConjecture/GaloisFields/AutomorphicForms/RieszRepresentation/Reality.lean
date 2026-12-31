import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RieszRepresentation.ConjugateSymmetry
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.RieszContinuousBounded
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem trp_bar_eq_conj {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) :
    W.tracePowerAtPrime i (bar p) g = conj (W.tracePowerAtPrime i p g) := by
  by_cases h : B.split (pl p)
  · obtain ⟨e1, e2, e3⟩ := ArtinGaloisProofs.A6Poly.bar_split p h
    simp only [TowerWithFamilies.tracePowerAtPrime, e2]
    rw [e3]
    generalize hv : pl (bar p) = v
    rw [e1] at hv
    subst hv
    cases p.1.2.1 <;> simp [h]
  · rw [ArtinGaloisProofs.A6Poly.bar_inert p h]
    simp only [TowerWithFamilies.tracePowerAtPrime, h, if_false]
    have := ArtinGaloisProofs.A6Poly.trace_real h ((g (pl p)) ^ deg p)
    simp only [SubmonoidClass.coe_pow] at this
    rw [this]

theorem e0_sup {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (hSW : SysW S) : ∀ v ∈ (W0 T Tw n gc).S, v ∈ E0 S := by
  intro v hv
  have hx : ∃ x, EOk S x := hSW.2
  unfold E0
  rw [dif_pos hx]
  exact hx.choose_spec.1 v hv

theorem asRe : ArtinGalois.AutomorphicHeckeAnalysis.Mz.AsRe := by
  intro hH
  intro k _ _ k' L K _ _ hS T gc hbf g n O hn κ Tw hN S hSW i τ π hM
  have hsub := e0_sup S hSW
  have ha : ∀ p, off (E0 S) ((base T).dat π) (bar p) = conj (off (E0 S) ((base T).dat π) p) := by
    intro p
    unfold off
    rw [place_conj_eq]
    by_cases hp : pl p ∈ E0 S
    · simp [hp]
    · rw [if_neg hp, if_neg hp]
      have hpW : pl p ∉ (W0 T Tw n gc).S := fun h => hp (hsub _ h)
      have hpW' : pl (bar p) ∉ (W0 T Tw n gc).S := by rw [place_conj_eq]; exact hpW
      have h1 := hM.2 p hpW
      have h2 := hM.2 (bar p) hpW'
      have d1 : (W0 T Tw n gc).dat π p = (base T).dat π p := if_neg hpW
      have d2 : (W0 T Tw n gc).dat π (bar p) = (base T).dat π (bar p) := if_neg hpW'
      have e1 := d1.symm.trans h1
      have e2 := d2.symm.trans h2
      refine e2.trans (Eq.trans ?_ (congrArg conj e1.symm))
      have hs : (Real.sqrt ((deg (bar p) : ℝ) * (nm (bar p) : ℝ)) : ℂ) = (Real.sqrt ((deg p : ℝ) * (nm p : ℝ)) : ℂ) := by
        rw [bar_deg, norm_conj_primePower_eq]
      have ht := trp_bar_eq_conj (W0 T Tw n gc) i p ((W0 T Tw n gc).ev i τ).2
      refine (congrArg₂ (· / ·) ht hs).trans ?_
      rw [map_div₀, Complex.conj_ofReal]
      rfl
  unfold PartialAsaiContinuation
  split_ifs with h
  · obtain ⟨hG, hGe⟩ := h.choose_spec
    set G := h.choose with hGdef
    set U : Set ℂ := {u | -1 / (((base T).rank π : ℝ) ^ 2 + 1) < u.re} with hU
    have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hUc : ∀ u ∈ U, conj u ∈ U := fun u hu => by simpa [hU] using hu
    have hGd : DifferentiableOn ℂ G U := hG.differentiableOn
    let G' : ℂ → ℂ := conj ∘ G ∘ conj
    have hG'd : DifferentiableOn ℂ G' U := by
      intro u hu
      have hd : DifferentiableAt ℂ G (conj u) := (hGd _ (hUc u hu)).differentiableAt (hUo.mem_nhds (hUc u hu))
      exact (differentiableAt_conj_conj_iff.2 hd).differentiableWithinAt
    have hG'a : AnalyticOnNhd ℂ G' U := (analyticOnNhd_iff_differentiableOn hUo).2 hG'd
    have hpos : (0 : ℝ) < ((base T).rank π : ℝ) ^ 2 + 1 := by positivity
    have h1U : (1 : ℂ) ∈ U := by
      show -1 / (((base T).rank π : ℝ) ^ 2 + 1) < (1 : ℂ).re
      rw [Complex.one_re]
      have : -1 / (((base T).rank π : ℝ) ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
      linarith
    have h0U : (0 : ℂ) ∈ U := by
      show -1 / (((base T).rank π : ℝ) ^ 2 + 1) < (0 : ℂ).re
      rw [Complex.zero_re]
      exact div_neg_of_neg_of_pos (by norm_num) hpos
    have hev : G =ᶠ[nhds (1 : ℂ)] G' := by
      have hO : IsOpen {u : ℂ | 1 / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
      have h1O : (1 : ℂ) ∈ {u : ℂ | 1 / 2 < u.re} := by
        show (1 : ℝ) / 2 < (1 : ℂ).re
        rw [Complex.one_re]; norm_num
      filter_upwards [hO.mem_nhds h1O] with u hu
      have hu' : 1 / 2 < (conj u).re := by simpa using hu
      show G u = conj (G (conj u))
      rw [hGe u hu, hGe (conj u) hu', map_mul, Complex.conj_conj, asai_shift_conj 1 _ ha u, Complex.conj_conj]
    have hEq := hG.eqOn_of_preconnected_of_eventuallyEq hG'a ((convex_halfSpace_re_gt _).isPreconnected) h1U hev
    have h0 : G 0 = conj (G 0) := by
      have := hEq h0U
      simpa [G'] using this
    show conj (G 0) = G 0
    exact h0.symm
  · simp
end ArtinGaloisProofs.RieszContinuousBounded
