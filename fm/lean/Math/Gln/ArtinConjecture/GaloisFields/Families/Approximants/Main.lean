import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ApproximantHypotheses
import Gln.ArtinConjecture.GaloisFields.Families.Approximants.LevelForms
import Gln.ArtinConjecture.GaloisFields.Families.Approximants.EulerPolynomialConvergence
set_option autoImplicit false
open Filter

theorem ArtinGalois.ApproximantBaseChange.approximantFormsAll_holds : ArtinGalois.ApproximantBaseChange.ApproximantFormsAll := by
  unfold ArtinGalois.ApproximantBaseChange.ApproximantFormsAll ArtinGalois.ZV.ApproximantEulerConvergence ArtinGalois.ZV.AllSl
  intro _ J D c A 𝔊 φ0 𝓕 a b Sl Bz _ _ _ _ hB χ x Fs hA
  refine ⟨?_, fun π X hE hπ v w hv hl => ArtinGaloisProofs.ZApU_f.conv 𝓕 Bz.ι (fun z => ?_) hA π X hE hπ v w hv hl⟩
  · obtain ⟨f, hf, -⟩ := hA.2.1
    filter_upwards [hf] with n hn
    exact ArtinGaloisProofs.ZApU_f.exists_isOf hA.1.2.1 hn.1
  · conv_lhs => rw [← RingEquiv.apply_symm_apply J.iC z]
    exact hB.ι _
