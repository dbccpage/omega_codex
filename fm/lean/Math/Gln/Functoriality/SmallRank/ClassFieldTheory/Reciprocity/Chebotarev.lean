import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNormCompatibility
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Chevalley
import Gln.Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
import Gln.Functoriality.SmallRank.LFunctions.Hecke.FunctionalEquation
section
namespace ClassFieldsTheory.S
variable (h1 : T.FirstInequality) (hF : T.HeckeFunctionalEquation₃)
theorem ng : T.NormGroupProperties := normGroup_properties (locUnr herbrandQuotientProperties_holds)
include hF
theorem i2 : T.SecondInequality := secondInequality_of_functionalEquation hF sumL ng openSub locNm
include h1
theorem rc : T.Recip := recip wa openSub existsIdeleNorm_holds ng locNm h1 (i2 hF)
theorem cheb' : WeilDeligneTheory.Cheb := cheb (rc h1 hF) hF sumL
theorem ge : WeilDeligneTheory.GlobEx := globEx (rc h1 hF) wa openSub existsIdeleNorm_holds ng locGal (locPow herbrandQuotientProperties_holds) (sUnit herbrandQuotientProperties_holds)
theorem hy : Hy :=
  { rc := rc h1 hF, wa := wa, os := openSub, ni := existsIdeleNorm_holds, ng := ng, ge := ge h1 hF
    lg := locGlob (rc h1 hF) wa openSub existsIdeleNorm_holds ng locGal (locPow herbrandQuotientProperties_holds) (sUnit herbrandQuotientProperties_holds) locNm (locAb herbrandQuotientProperties_holds)
    rg := realGlob (rc h1 hF) wa openSub existsIdeleNorm_holds ng locGal (locPow herbrandQuotientProperties_holds) (sUnit herbrandQuotientProperties_holds)
    ch := WeilDeligneTheory.chevalley (WeilDeligneTheory.chebotarev (cheb' h1 hF)) }
theorem classFieldTheory_holds₂ : WeilDeligneTheory.CFT := WeilDeligneTheory.classFieldTheory_of_rec_of_existence (locRec (hy h1 hF)) (locEx (hy h1 hF)) (globRec (hy h1 hF)) (ge h1 hF)
end ClassFieldsTheory.S
end
section
namespace ClassFieldsTheory
theorem heckeFunctionalEquation_holds₃ : T.HeckeFunctionalEquation₃ := hfe theta
theorem secondInequality_holds : T.SecondInequality := S.i2 heckeFunctionalEquation_holds₃
theorem recip' : T.Recip := S.rc firstInequality_holds heckeFunctionalEquation_holds₃
theorem classFieldTheory_of_reciprocity : WeilDeligneTheory.CFT := S.classFieldTheory_holds₂ firstInequality_holds heckeFunctionalEquation_holds₃
theorem chebotarev_holds₂ : WeilDeligneTheory.Cheb := S.cheb' firstInequality_holds heckeFunctionalEquation_holds₃
end ClassFieldsTheory
end
