import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.ExistenceStatement
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.MeasureOfBoundedForm
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LinearFormValue
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.TestFunctionInvariance
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.IdeleClassRepresentatives
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LocalTateIntegrals
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.Unfolding
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def HeadTateGlobalOf : Prop :=
  HeadUnfold → HeadTateFE → HeadTateOut → HeadTateMid → HeadTateP → HeadFourierInv → HeadTateGlobal

def ThetaMeasureAssembly : Prop :=
  HeadMeasOf → U.HeadProfinite → HeadFormBound → HeadTestSplit → HeadCycle → HeadFormValue → HeadTestInv →
    HeadSteps12 → HeadTateGlobal → HeadData → HeadPerConst → InterpolatingMeasureOfCocycle

end ArtinAllFieldsProofs.Z.X
