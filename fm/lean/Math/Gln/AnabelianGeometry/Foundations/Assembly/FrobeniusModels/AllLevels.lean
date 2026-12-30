import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.FromThreeStatements
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.Residue
import Gln.AnabelianGeometry.Foundations.Algebra.DerivativeUnit.Main

noncomputable section

namespace PadicSections
namespace G
namespace ModelFactsAllLevels

theorem model_facts_hold : WittFunctionFieldModel.FactsHold :=
  PadicSections.G.FactsThree.factsHold_of_three PadicSections.G.FrobeniusDecompositionMain.frobeniusDecomposition_holds PadicSections.G.TeichmullerRingResidueProof.teichmullerRingResidue_holds
    PadicSections.G.DerivativeUnit.derivativeUnit_holds

end ModelFactsAllLevels
end G
end PadicSections
