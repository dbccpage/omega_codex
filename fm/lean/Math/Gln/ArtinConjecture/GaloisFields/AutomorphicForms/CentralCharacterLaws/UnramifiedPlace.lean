import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacterLaws.Uniformizer
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacterLaws.Units
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacterLaws.WhittakerCentre
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.ConjugateForm
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.Cen2.locN_holds : ArtinGalois.AutomorphicHeckeAnalysis.Cen2.SplitCentralLawUnramified := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Cen2.SplitCentralLawUnramified
  intro ht k _ _ G Q m ωv Φ E c ζ P hTest hc hf hP hU φ ω a hω hφ hs ha x
  obtain ⟨g0, h0⟩ : ∃ g0, φ g0 ≠ 0 := by
    by_contra h
    exact hφ (funext fun g => by_contra fun hg => h ⟨g, hg⟩)
  obtain ⟨ar, ε, r, hL⟩ := ht.llc.2.2.1
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.TensorFunctionalEquation.unif_ex Q.w
  have hωϖ : ω (ArtinGaloisProofs.F8B_cen.loc Q.w ϖ) = a.prod := by
    have e := ArtinGaloisProofs.F8B_cen.apply_dia_uniformizer_mul_of_satake hs ϖ hϖ g0
    rw [hω] at e
    exact mul_right_cancel₀ h0 e
  have key : ∀ o (z : Q.x.Kˣ), E.W₁ o (RamanujanSelberg.blockScalarDiagonal (m + 1) z) = ω (ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele Q.w z) := by
    intro o z
    obtain ⟨χ, hχ⟩ := ArtinGaloisProofs.a5_cc.cc_of (E.τ₁ o)
    have he : ∀ y : Q.x.Kˣ, (χ y : ℂ) = ω (ArtinGaloisProofs.F8B_cen.loc Q.w y) := by
      intro y
      obtain ⟨n', u, rfl⟩ := ArtinGaloisProofs.FamilyCount.unit_decomp hϖ y
      have hu := (ArtinGaloisProofs.FamilyCount.integers_isUnit_iff (x := LocalCorrespondence.lf Q.w)).1 u.isUnit
      have h1 : χ (Units.map (Q.w.adicCompletionIntegers k).subtype.toMonoidHom u) = 1 :=
        ArtinGaloisProofs.LocalCentralDeterminant.cc_unr ht.llc hL (hP o) (hU o) hχ _ hu
      have h2 : (χ ϖ : ℂ) = ω (ArtinGaloisProofs.F8B_cen.loc Q.w ϖ) := by
        rw [ArtinGaloisProofs.LocalCentralDeterminant.cc_unif hL (hP o) (hU o) hχ hϖ, hωϖ, ha]
      rw [← ArtinGaloisProofs.LocalCentralDeterminant.centralCharacterUnit_val hω h0, map_mul, map_mul, map_zpow, map_zpow, map_mul, map_zpow, h1, one_mul,
        Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ArtinGaloisProofs.LocalCentralDeterminant.centralCharacterUnit_val hω h0,
        ArtinGaloisProofs.LocalCentralDeterminant.centralCharacter_loc_unit_eq_one hω h0 hs u, one_mul, ArtinGaloisProofs.LocalCentralDeterminant.centralCharacterUnit_val hω h0, h2]
    rw [ArtinGaloisProofs.LocalCentralDeterminant.whittaker_apply_centre _ hχ (E.wh o).1 z, (E.one o).1, mul_one, he, ArtinGaloisProofs.LocalCentralDeterminant.finiteUnitIdele_eq_localIdele]
  have := E.prob
  have hW1 : Q.SplitWhittakerOfTestFunction Φ 1 1 = c := by
    rw [E.mean]
    simp [hf, (E.one _).1, (E.one _).2]
  have hWz : Q.SplitWhittakerOfTestFunction Φ (RamanujanSelberg.blockScalarDiagonal (m + 1) x) 1 = c * ω (ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele Q.w x) := by
    rw [E.mean]
    simp [hf, key, (E.one _).2]
  have e := ArtinGaloisProofs.LocalCentralDeterminant.WPhi_dia_eq_centralCharacter_inv_mul Q Φ ωv hTest x 1
  rw [hWz, hW1, map_inv, Units.val_inv_eq_inv_val] at e
  have e2 : ω (ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele Q.w x) = (ωv x : ℂ)⁻¹ := by
    rw [mul_comm] at e
    exact mul_right_cancel₀ hc e
  rw [e2, mul_inv_cancel₀ (Units.ne_zero _)]
