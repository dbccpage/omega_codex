import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.Basic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaTower.Step
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.occ

theorem a2i_of_in (h : ArtinGalois.CuspidalCohomologyInputs.CuspidalCohomologyHypothesesFlath) : ArtinGalois.RCt.A2i := by
  obtain ⟨⟨⟨hA2o, hFrN, hPar, hL1b, hGN, hCoh, hArch, hWig, hPsi⟩, hHWD, hCusp, hVec, hWt, hSph⟩, hFl⟩ := h
  exact ArtinGalois.ArchimedeanStandardDatum.parabolicStepImplication_holds₄ ⟨hHWD, hGN, hCusp, hCoh, hWt, hArch, hVec, ArtinGalois.ArchimedeanStandardDatum.zStep_holds⟩

end ArtinGaloisProofs.occ
