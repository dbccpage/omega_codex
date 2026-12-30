import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.SecondComposition
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.SimplePointComponents
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaNeighbourhood.Statements
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.GaloisActionStatement
import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Statement
import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.Statement
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.ContinuityStatement
import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PartsStatement
import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.DescentLevel.Statement
import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.Statement
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.ApproximantsStatement
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.SecondHypotheses
open ArtinGalois.Fam

def C_11 : Prop := F11_one.N_join → HidaExistenceSeparation.N_join → PointSeparation.PointSeparationOfFibreProperties → PointSeparation.HeckeElementSeparatesFibre → PointSeparation.ApproximantUniqueInFibre → PointSeparation.EtaleAtApproximantPoint →
  HidaVanishing.N_join → HidaVanishing.RootsAreHeckeValues → HidaVanishing.PCo → PointUniqueness.N_join → NearbyPoints.N_join → NearbyPoints.NearSep →
  NearbyPoints.NearEx → F11_one.PDense → UnramifiedIwasawaPoints.N_join → UnramifiedIwasawaPoints.IwasawaPointExtensionForall → UnramifiedIwasawaPoints.DerivativeClearsDenominatorsForall → UnramifiedIwasawaPoints.TensorIntegrallyClosedForall →
  UnramifiedIwasawaPoints.PDenseW → LimitEigensystemImplication → SimplePointUniqueComponentImplication → OccurringPointsClosed → SimplePointLifting → SimplePointEtaleOverBase → N_F11_1

def C_120 : Prop := F12_zero.N_join → WeightGaloisAction.N_sig → WeightGaloisAction.N_coord → WeightGaloisAction.NormInvariantUnderConjugation → WeightGaloisAction.PTorsor →
  WeightGaloisAction.SplitWeightSpaceProduct → WeightGaloisAction.SplitDiamondGroupPower → ConjugateForm.N_join → ConjugateForm.ConjugateFormOrdinary₂ → ConjugateForm.ConjugateFormBlocks₂ → ConjugateForm.ConjugateFormLevel₂ →
  ConjugateForm.ConjugateFormSatake → N_F12_0

def C_121a : Prop := F12_one.N_join → F12_one.P_cont → CharacterContinuity.N_lim → CharacterContinuity.PAxFrob → F12_one.NonvanishingAtFiniteOrderPoint → N_F12_1a

def C_eul : Prop := TwistedEulerPolynomialsAnalytic.N_join → TwistedEulerPolynomialsAnalytic.PTr → TwistedEulerPolynomialsAnalytic.TraceApproximationForProduct → TwistedEulerPolynomialsAnalytic.PBd → TwistedEulerOfTraceFormula

def FixedComponentDescentBothForms : Prop := FixedComponentDescentParts.N_join → FixedComponentDescentParts.AnchorFixedByGenerator → CyclicDescentUnramified.N_join → CyclicDescentLevel.N_join → CyclicDescentLevel.DescentFixedVectorLevel →
  CyclicDescentOldform.N_join → CyclicDescentOldform.OrdinarityDescends → CyclicDescentOldform.BlocksDescend → CyclicDescentHeckeAlgebra.N_join → CyclicDescentHeckeAlgebra.PBr → CyclicDescentHeckeAlgebra.BaseChangeMapFractionField →
  FixedComponentDescentParts.DescentParameterTotallyRamified → TwistedEulerPolynomials₂.N_join → TwistedEulerPolynomials₂.LocalEulerProductAtRamifiedPlace → TwistedEulerPolynomials₂.TwistedEulerPolynomialUnique → TwistedEulerPolynomials₂.AnchorIsClassical → TwistedEulerPolynomials₂.UnramifiedEulerPolynomial →
  FixedComponentBaseChangeOfParts → FixedComponentDescentOfInputs ∧ FamilySecondComposition.FixedComponentBaseChangeImplication
end ArtinGalois.Fam.SecondHypotheses
