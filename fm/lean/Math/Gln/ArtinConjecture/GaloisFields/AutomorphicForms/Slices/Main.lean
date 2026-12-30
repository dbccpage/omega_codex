import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.SupportBox
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceAssembly
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sv.localSliceAssembly_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sv.LocalSliceAssembly := ArtinGaloisProofs.SliceMinorEstimates.j_of_psi ArtinGaloisProofs.SliceMinorEstimates.psi_holds

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sv.xCnt_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceCountAndMinimum :=
  ⟨ArtinGaloisProofs.SliceMinorEstimates.slCnt, ArtinGaloisProofs.SliceMinorEstimates.slMin_of ArtinGaloisProofs.SliceMinorEstimates.conjStd⟩

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sv.xSup_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceSupportBoundOfUnimodular := fun _ _ => ArtinGaloisProofs.SliceMinorEstimates.sllSup
