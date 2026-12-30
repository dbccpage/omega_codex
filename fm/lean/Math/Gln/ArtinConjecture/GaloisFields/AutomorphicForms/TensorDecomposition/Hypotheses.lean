import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TopCase
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterAssembly
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.Parameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.IsobaricParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.TotallyComplexField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Weight
import Gln.ArtinConjecture.GaloisFields.RealGroups.LocalParameters.ArchimedeanPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.VectorExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaTower.Step
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Wigner
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalNotSum
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.Existence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false

namespace ArtinGaloisProofs.p2fin
open ArtinGalois.RCt ArtinGalois.ArchimedeanStandardDatum ArtinGalois.CuspidalCohomologyInputs

theorem cuspidalCohomologyHypothesesFlath_holds : ArtinGalois.CuspidalCohomologyInputs.CuspidalCohomologyHypothesesFlath := by
  have hIn : ArtinGalois.ArchimedeanStandardDatum.InGt := ⟨hWD_holds, gNEx_holds, cuspN_holds, cohN_holds, wtN_holds, archN_holds, vecN_holds,
    zStep_holds⟩
  have hTop : ArtinGalois.RCt.TopOf := topOfOf_holds hIn wignerLemmaHarmonicForms_holds psiN_holds
  have hSph : ArtinGalois.CuspidalCohomologyInputs.SphEx' := sphEx2_holds
  have hAF := isobaric_parameters_holds hWD_holds hSph step_holds hTop
  have hPar : ArtinGalois.RCt.ParDAll := parDOf_holds hWD_holds step_holds hTop
  exact ⟨⟨⟨hAF.1, hAF.2, hPar, cuspidal_eigensystem_not_sum, gNEx_holds, cohN_holds, archN_holds, wignerLemmaHarmonicForms_holds, psiN_holds⟩,
    hWD_holds, cuspN_holds, vecN_holds, wtN_holds, hSph⟩, flathOpenLevel_holds⟩

end ArtinGaloisProofs.p2fin
