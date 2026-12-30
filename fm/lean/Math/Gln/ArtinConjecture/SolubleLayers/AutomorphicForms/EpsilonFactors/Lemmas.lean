import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SmallParameterRegular
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalDataOfSums
import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericityAndGamma
import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.Unramified
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.UniquenessStatement
import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericPoints
namespace ArtinSoluble.X.L7
open ArtinGalois.AutomorphicHeckeAnalysis
theorem DataX2_holds (h : SmallParameterRegular.DataX3) (r : SmallParameterRegular.RegSmall) : ConditionalGenericData.DataX2 := h r
theorem ParGen_holds (h : GammaParameterGeneric.ParGen6) (a : ArtinGalois.AutomorphicAnalyticInputs.Tree) (b : ArtinGalois.BaseChangeIntermediate.NearPar) (c : ArtinGalois.AdelicMeasuresSpectralDensities.TrMeas) (d : ParameterGenericNonempty.FixDataNonempty)
    (e : ParameterExponentBound.ExpPt) (f : L8.TrEx) : LocalMeanUniquenessFixedData.ParGen := h a b c d e f
theorem GamPar_holds (h : GammaParameterGeneric.GamPar4) (a : ArtinGalois.AutomorphicAnalyticInputs.Tree) (b : ParameterGenericNonempty.FixDataNonempty) (c : L8.TrEx) (d : ArtinGalois.AdelicMeasuresSpectralDensities.TrMeas) :
    LocalMeanUniquenessFixedData.GamPar := h a b c d
theorem EpsUnr9_holds (h : UnramifiedEpsilonTempered.EpsUnr9b) (t : UnramifiedEpsilonTempered.TemperedIsGeneric) (w : UnramifiedEpsilonTempered.EpsTw) : EpsilonProductPieces.EpsUnr9 :=
  fun a b c d e => h a b c d e t w
theorem LocUniq_holds (h : LocalUniquenessRestated.LocUniqP) : LocalMeanUniquenessFixedData.LocUniq' := h
theorem GenPt_holds (h : LocalMeanUniquenessFixedData.ParGen) : GenericPointParameter.GenPt := fun k _ _ k' L K _ _ hS T r c t S pt a ε rr hL w σ s =>
  ((h k k' L K hS T r c t S pt a ε rr hL w).1 σ s).imp_right And.left
end ArtinSoluble.X.L7
