import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.IsobaricParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TopCase
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.Parameters
import Gln.ArtinConjecture.GaloisFields.RealGroups.LocalParameters.ArchimedeanPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.TotallyComplexField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.VectorExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Wigner
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Weight
import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaTower.Step
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.Existence
namespace ArtinSoluble.X.Clozel
open ArtinGalois.RCt ArtinGalois.ArchimedeanStandardDatum ArtinGalois.CuspidalCohomologyInputs
theorem inGt : InGt := ⟨hWD_holds, gNEx_holds, cuspN_holds, cohN_holds, wtN_holds, archN_holds, vecN_holds, zStep_holds⟩
theorem topOf : TopOf := topOfOf_holds inGt wignerLemmaHarmonicForms_holds psiN_holds
theorem a2i : A2i := parabolicStepImplication_holds₄ inGt
theorem a2o : A2o := (isobaric_parameters_holds hWD_holds sphEx2_holds step_holds topOf).1
theorem frN : FrN := (isobaric_parameters_holds hWD_holds sphEx2_holds step_holds topOf).2
theorem parDAll : ParDAll := ParDOf_holds hWD_holds step_holds topOf
end ArtinSoluble.X.Clozel
