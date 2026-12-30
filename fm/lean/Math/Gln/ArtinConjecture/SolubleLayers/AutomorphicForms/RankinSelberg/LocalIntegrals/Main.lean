import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.ProductCutoff
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.UnfoldingInStages
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.ThetaIntegrable
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.PeterssonPositivity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalPeriods.Main
import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.FubiniMain
import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.LocalConjugation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeriodInvariance.Main
import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.MemberComponents
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.A12.Loc
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
attribute [local instance] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_measurableSpace_gl_adicCompletion ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_borelSpace_gl_adicCompletion
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {m : ℕ}

theorem scalar_product_eq_prod_local_integrals : ArtinGalois.AutomorphicHeckeAnalysis.Mz.XLocY := fun hU hW hF hA hV hT h1 h2 hy =>
  ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.j2_holds (ArtinSoluble.X.A12.Weil.W2_of hy (PhiIntJ_holds PhiIntB_holds)) generalLinearFubiniProduct_holds
    (hilbert90CutoffProduct_of hy hW ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂.memberLocalComponentsExist_holds) phiFac_holds barLoc_holds (xPerH_holds hF hy.2.1) xLift_holds
    hU hW hF hA hV hT h1 h2 hy

end ArtinSoluble.X.A12.Loc
