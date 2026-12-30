import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnramifiedOperators.FixedVectorOperator
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.UnramifiedHeckeOperator
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem ArtinGalois.Fam.unramifiedHeckeOfLocal_holds : ArtinGalois.Fam.UnramifiedHeckeOfLocal := by
  unfold ArtinGalois.Fam.UnramifiedHeckeOfLocal ArtinGalois.Fam.UnramifiedHeckeAction
  intro hK hL B D c W0 hyp226 hNS w hw h u hu hh n χ f φ hfin hm hF hsph hE πU hπ
  obtain ⟨c0, hc0⟩ := hK B D c W0 hyp226 hNS n χ f φ hfin hm hF hsph hE πU hπ
  refine ⟨c0, fun cc hcc o ψ hψ => ?_⟩
  have hA : IsSupportedAtPlace₂ h w := by
    intro g hg w' hne hin
    have hcond : atW D w g ∈ IntegralGeneralLinear₃ D w ∧ ∀ v, v ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g ∈ Ucg (D := D) v) ∧
        (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g = 1) := by
      by_contra hc
      exact hg ((hh g).2 hc)
    exact (hcond.2 w' hne).1 hin
  have h0e : ArtinGaloisProofs.LocalHeckeFunction.h0f h w = fun g => if g ∈ IntegralGeneralLinear₃ D w then u else 0 := by
    funext y
    show h.h (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y) = _
    by_cases hy : y ∈ IntegralGeneralLinear₃ D w
    · rw [if_pos hy]
      refine (hh _).1 ⟨?_, ArtinGaloisProofs.LocalHeckeFunction.loc_cond w y⟩
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact hy
    · rw [if_neg hy]
      refine (hh _).2 fun hc => hy ?_
      have := hc.1
      rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalHeckeFixedVectors.lr_ex hw h hA
  have hH0 := ArtinGaloisProofs.LocalHeckeFunction.isH0_h0f hw h
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.LocalComponentExistence₂.loc_ex' (⟨D.N, (lastIndex₂ D).pos, φ, hF.1⟩ : RamanujanSelberg.Form D.K) rfl hsph w
  obtain ⟨T, hT⟩ := ArtinGaloisProofs.LocalHeckeFixedVectors.T_ex hH0 hR σ
  have k1 := hc0 cc hcc o ψ hψ w hw _ hH0 h (ArtinGaloisProofs.LocalHeckeFunction.isLift hw h hA) σ hσ T hT
  rw [h0e] at hT
  exact k1.trans (hL B D c hyp226 hNS w hw u hu φ hF.1 hsph σ hσ T hT)
