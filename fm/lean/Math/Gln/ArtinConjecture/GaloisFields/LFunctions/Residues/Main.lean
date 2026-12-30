import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.IntegratedResidue
import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.Step
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.ContourResidueClaims
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims

theorem kRes_holds : PoleResidueDoubleState := by
  intro B c W hyp
  obtain ⟨K1, T1, -, hI⟩ := kInt_holds B c W hyp
  obtain ⟨-, ax, hT, -, hCE⟩ := hyp
  obtain ⟨T0, hT0⟩ := ArtinGaloisProofs.ContourResidueLimit.exists_env_of_choiceEx ax hCE
  refine ⟨1, max T0 T1, one_pos, fun i hi => ?_⟩
  intro M Φ b m π S mt bb hD a ha hz
  obtain ⟨hCh, hΦ, hpool, hrk, hPM, hbbS, hbbM⟩ := hD
  have E := hT0 i (le_trans (le_max_left _ _) hi)
  have h : ArtinGaloisProofs.ContourResidueLimit.Hy W c i M π S mt bb a :=
    ⟨ax, hT.2.2.2.2.1, E, hCh, hPM, hpool, hrk, hbbS, hbbM, ha, hz⟩
  exact ArtinGaloisProofs.ContourResidueLimit.one h hΦ (hI i (le_trans (le_max_right _ _) hi) M hCh Φ b hΦ m π hpool hrk (insert bb.1 S)
    (Function.update mt bb.1 (some a.1)) (ArtinGaloisProofs.ContourResidueLimit.PM_insert_update h))

end ArtinGalois.ContourResidueClaims
