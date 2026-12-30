import Gln.Functoriality.SmallRank.Assembly.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.RealPlaceInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BaseChangeInduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Main
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.ConverseForInduction
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicTensorProduct
structure FunctorialityHypotheses : Prop extends Op1 where
  tt2 : CMBaseChange.ParahoricTensorTransfer
  gal : PolarisedDeformation.GaloisRepresentationAtSplitPlace
  c16 : WeakInductionBaseChangeOverBase
  x16 : CMExtensionIsobaricStatement
  c5k : C5k
namespace FunctorialityHypotheses
variable (O : FunctorialityHypotheses)
include O
theorem supercuspidalCorrespondenceExists_holds : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.supercuspidalCorrespondence_of_galois O.core BaseChangeAndInduction.Main.archimedeanBaseChange_holds O.gal
theorem recS : LocalLanglandsCorrespondence.RecS := (LocalLanglandsCorrespondence.fin3 O.core BaseChangeAndInduction.Main.archimedeanBaseChange_holds O.gal).2.2.2.2.2.2.2.2.2.2.1
theorem recT : LocalLanglandsCorrespondence.ReciprocityTransport := (LocalLanglandsCorrespondence.fin3 O.core BaseChangeAndInduction.Main.archimedeanBaseChange_holds O.gal).2.2.2.2.2.2.2.2.2.2.2.1
theorem exT : LocalLanglandsCorrespondence.ExT := (LocalLanglandsCorrespondence.fin3 O.core BaseChangeAndInduction.Main.archimedeanBaseChange_holds O.gal).2.2.1
theorem op2 : FunctorialityClauseHypotheses := ⟨O.toOp1, O.tt2, O.supercuspidalCorrespondenceExists_holds, (LocalLanglandsCorrespondence.fin3 O.core BaseChangeAndInduction.Main.archimedeanBaseChange_holds O.gal).1, O.exT, O.recS⟩
theorem X2' : X2 := x2 O.core.gl O.x16 O.toOp1.bcN v4 square_lift O.exT O.recT O.supercuspidalCorrespondenceExists_holds
theorem reI' : ReInd := real_place_induction O.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms
variable (a : WeakInductionRealOrCM) (b : WeakBaseChangeRealOrCM)
include a
theorem C1 : TotallyRealAndCMFunctoriality.C1 TotallyRealAndCMFunctoriality.IsTotallyRealField ∧ TotallyRealAndCMFunctoriality.C1 TotallyRealAndCMFunctoriality.IsCMNumberField := c1 O.supercuspidalCorrespondenceExists_holds dict O.op2.smF O.recS a O.X2' O.reI'
theorem C5 : TotallyRealAndCMFunctoriality.ArtinAutomorphyTotallyReal := c5 O.core.gl O.supercuspidalCorrespondenceExists_holds dict O.op2.smF O.recS O.c5k O.toOp1.dn3 v4 O.toOp1.bcN O.exT (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds O.core.gl) a
  O.X2' O.reI'
include b
theorem C6 : TotallyRealAndCMFunctoriality.IsobaricBaseChange TotallyRealAndCMFunctoriality.IsTotallyRealField ∧ TotallyRealAndCMFunctoriality.IsobaricBaseChange TotallyRealAndCMFunctoriality.IsCMNumberField :=
  c6 O.supercuspidalCorrespondenceExists_holds O.recT dict O.op2.smF O.recS b O.X2' (real_place_restriction O.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms a O.reI')
theorem thmC (c : TotallyRealAndCMFunctoriality.SolubleExtensionFieldCase) : TotallyRealAndCMFunctoriality.FunctorialityTheorems :=
  ⟨(O.C1 a).1, (O.C1 a).2, O.op2.C2', O.op2.C3a, c, O.op2.C3c, O.op2.C4, O.C5 a, (O.C6 a b).1, (O.C6 a b).2⟩
end FunctorialityHypotheses
end TotallyRealFunctoriality
