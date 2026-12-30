import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.LocalConstants
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.Mz

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem rpow_eq_prod_localLowerBound (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw) :
    (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ)) = ∏ v ∈ PlacesOfRealSubfield Tw, lo Tw n v i.1 := by
  show Tw.T i.1 ^ (-(((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - 1) / 4)) = _
  unfold lo
  rw [← Finset.prod_filter, T_rpow]
  refine Finset.prod_congr rfl fun v _ => ?_
  congr 1
  push_cast
  ring

theorem T_nonneg2 (Tw : Tower k) (e : ℕ) : 0 ≤ Tw.T e := by
  unfold Tower.T
  exact Finset.prod_nonneg fun w _ => pow_nonneg (by unfold RamanujanSelberg.q; positivity) _

theorem member_form (hTr : Tree) (Tw : Tower2 k) (n : ℕ) (hN : Tw.N = 2 * n + 1)
    (i : ArtinGalois.PW.Fam Tw) : ∃ t ∈ i.2.1, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ),
      Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ := by
  obtain ⟨t, ht, f, hm⟩ := fam_mem hTr Tw i
  obtain ⟨n', pos, φ, hφ⟩ := f
  have hn : n' = 2 * n + 1 := hm.1.1.trans hN
  subst hn
  exact ⟨t, ht, φ, hφ, hm⟩

theorem tiedLocalFactorProductBound_t (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS) (hTr : Tree) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hSphericalCuspFormTranslate : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate)
    (hEP : ArtinGalois.BaseChangeLemmaOfInputs.EllPar) (hSCF : ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform) (hSf : SupercuspidalSchurConstantBound) (hLoc : LocalWhittakerBounds₂)
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ)
    (Tw : Tower2 k) (hN : Tw.N = 2 * n + 1) (S : Sys T Tw n gc g κ O) : let W := W0 T Tw n gc
    (∀ i, ∃ B, IsTiedLocalFactorProduct S i B) ∧ ∃ C : ℝ, 0 < C ∧ ∀ i B, IsTiedLocalFactorProduct S i B →
      C⁻¹ * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) ≤ B ∧ B ≤ C * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) := by
  intro W
  refine ⟨fun i => ?_, ?_⟩
  · have hoff : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
    obtain ⟨f, hf1, hf2, hP⟩ := S.pure i 0 hoff
    unfold ArtinGalois.SliceCentralCharacter.Pure at hP
    obtain ⟨Φs, Φi, hP1, hP2, hP3, hP4⟩ := hP
    obtain ⟨t, ht, φ, hφ, hm⟩ := member_form hTr Tw n hN i
    have hbv : ∀ v : (W0 T Tw n gc).S, ∃ bv : ℝ, ∃ (h : (places k).split v.1) (E : SplitWhittakerFamily (g.Qs v.1 h) (2 * n) (Φs v.1 h))
        (o : E.Ω), Φs v.1 h = (g.Qs v.1 h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ (g.Qs v.1 h).Bv (Φs v.1 h) (E.τ₁ o) (E.τ₂ o) bv ∧
        (E.τ₁ o).IsDual (E.τ₂ o) ∧ ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
          Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v.1 h).w φ (E.τ₁ o) := by
      intro v
      have hvS : v.1 ∈ PlacesOfRealSubfield Tw := v.2
      have h : (places k).split v.1 := split_of_mem_towerPlaces Tw v.1 hvS
      obtain ⟨ω, E, -, hdu, hif⟩ := hP3 v.1 h
      split_ifs at hif with hh
      swap
      · exact absurd v.2 hh
      haveI := E.prob
      obtain ⟨o⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure E.μ
      obtain ⟨-, hΦ, hyp496⟩ := hif o
      have hQ := g.hs v.1 h
      have hwS : (g.Qs v.1 h).w ∈ Tw.S := by
        rw [hQ.1]
        unfold PlacesOfRealSubfield at hvS
        exact Finset.mem_subtype.1 hvS
      have hL := hyp496 t ht φ hφ hm
      have hSC := sc_of_member hTr hSL hSphericalCuspFormTranslate hEP hm _ hwS (E.τ₁ o) hL
      have hω := exists_unitary_centralCharacter_component (⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ : RamanujanSelberg.Form k) _ (E.τ₁ o) hL
      obtain ⟨bv, hbv⟩ := exists_inverseFormalDegree hSch g.G (g.Qs v.1 h) (2 * n) hQ.2.1 hQ.2.2.1 (E.τ₁ o) (E.τ₂ o) hSC (hdu o) hω
        (E.W₁ o) (E.wh o).1 (E.W₂ o) (E.wh o).2 (E.one o).1 (E.one o).2
      refine ⟨bv, h, E, o, hΦ, ?_, hdu o, hyp496⟩
      exact (congrArg (fun Φ => (g.Qs v.1 h).Bv Φ (E.τ₁ o) (E.τ₂ o) bv) hΦ).mpr hbv
    choose bf hbf using hbv
    exact ⟨∏ v : (W0 T Tw n gc).S, bf v, f, Φs, Φi, ⟨hf1, hf2, hP1, hP2, hP3, hP4⟩, bf, hbf, rfl⟩
  · have hc : ∀ v, _ := fun v => consts_v2 hSch hTr hSL hSphericalCuspFormTranslate hEP hSCF hSf hLoc g Tw n hN v
    choose c C hc hC hbd using hc
    have hcP : 0 < ∏ v ∈ PlacesOfRealSubfield Tw, c v := Finset.prod_pos fun v _ => hc v
    have hCP : 0 < ∏ v ∈ PlacesOfRealSubfield Tw, C v := Finset.prod_pos fun v _ => hC v
    refine ⟨max (∏ v ∈ PlacesOfRealSubfield Tw, C v) (∏ v ∈ PlacesOfRealSubfield Tw, c v)⁻¹, lt_max_of_lt_left hCP, fun i B hBS => ?_⟩
    obtain ⟨f, Φs, Φi, -, b, hb, rfl⟩ := hBS
    obtain ⟨t, ht, φ, hφ, hm⟩ := member_form hTr Tw n hN i
    have hv : ∀ v ∈ (Finset.univ : Finset (W0 T Tw n gc).S),
        c v.1 * lo Tw n v.1 i.1 ≤ b v ∧ b v ≤ C v.1 * lo Tw n v.1 i.1 := by
      intro v _
      obtain ⟨h, E, o, hΦ, hBv, hdu, hyp496⟩ := hb v
      have hBv' : (g.Qs v.1 h).Bv ((g.Qs v.1 h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o)) (E.τ₁ o) (E.τ₂ o) (b v) :=
        (congrArg (fun Φ => (g.Qs v.1 h).Bv Φ (E.τ₁ o) (E.τ₂ o) (b v)) hΦ).mp hBv
      exact hbd v.1 h v.2 i.1 t φ hφ hm (E.τ₁ o) (E.τ₂ o) (hyp496 t ht φ hφ hm) hdu (E.W₁ o) (E.wh o).1 (E.W₂ o)
        (E.wh o).2 (E.one o).1 (E.one o).2 (b v) hBv'
    have hpr := prod_two_sided Finset.univ b (fun v => c v.1 * lo Tw n v.1 i.1) (fun v => C v.1 * lo Tw n v.1 i.1)
      (fun v _ => mul_nonneg (hc v.1).le (lo_nonneg Tw n v.1 i.1)) hv
    have e1 : ∀ a : (places k).V → ℝ, ∏ v : (W0 T Tw n gc).S, a v.1 * lo Tw n v.1 i.1 =
        (∏ v ∈ PlacesOfRealSubfield Tw, a v) * (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ)) := by
      intro a
      rw [rpow_eq_prod_localLowerBound, ← Finset.prod_mul_distrib]
      exact Finset.prod_coe_sort (PlacesOfRealSubfield Tw) (fun v => a v * lo Tw n v i.1)
    rw [e1, e1] at hpr
    set X := (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ))
    have hX : 0 ≤ X := Real.rpow_nonneg (T_nonneg2 Tw.toTower _) _
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ hX) hpr.1
      have := inv_anti₀ (inv_pos.2 hcP) (le_max_right (∏ v ∈ PlacesOfRealSubfield Tw, C v) (∏ v ∈ PlacesOfRealSubfield Tw, c v)⁻¹)
      rwa [inv_inv] at this
    · exact hpr.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)

theorem xBv_of (hSf : SupercuspidalSchurConstantBound) : ArtinGalois.AutomorphicHeckeAnalysis.Mz.XBv := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mz.XBv ArtinGalois.AutomorphicHeckeAnalysis.Mz.TiedLocalFactorProductBound
  intro hSL hSCF hEP hSphericalCuspFormTranslate hSch hMS hSp hNP hIn hTr hSat hLoc hCT hE2 hFC hAs k _ _ k' L K _ _ hS T gc hB g n O hn
  exact ⟨0, fun κ _ Tw hN S => tiedLocalFactorProductBound_t hSch hTr hSL hSphericalCuspFormTranslate hEP hSCF hSf hLoc T gc g n O κ Tw hN S⟩

end ArtinGaloisProofs.SplitPlacesMass
