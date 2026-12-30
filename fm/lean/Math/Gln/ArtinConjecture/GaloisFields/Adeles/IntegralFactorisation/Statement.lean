import Gln.ArtinConjecture.GaloisFields.Adeles.IntegralFactorisation.Reduction
import Gln.ArtinConjecture.GaloisFields.Adeles.IntegralFactorisation.Fubini
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.RankZeroFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis

theorem factorisation_of_general_factorisation (hF : ArtinGalois.AutomorphicHeckeAnalysis.Fg.FactGen) (hL : ArtinGalois.AutomorphicHeckeAnalysis.Fg.ConjLoc) : ArtinGalois.AutomorphicHeckeAnalysis.Sx.GlobalFactorisationClaim :=
  ArtinGaloisProofs.GlobalIntegralFactorisation.globalFactorisation_of_general_of_archimedean hF (ArtinGaloisProofs.GlobalIntegralFactorisation.archFac_of hL)

theorem yAm_of (hI : ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure.AmInfFin) (hB : ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure.IntegralPointsCompactNhds) : ArtinGalois.AutomorphicHeckeAnalysis.Fg.YAm := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fg.YAm
  exact fun hL => ⟨ArtinGaloisProofs.GlobalIntegralFactorisation.archFac_of hL, ArtinGaloisProofs.GlobalIntegralFactorisation.antiInvariantAdelicFubini_of_local hI hB hL⟩

end ArtinGalois.AutomorphicHeckeAnalysis
