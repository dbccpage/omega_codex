import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.Statements
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.SmoothedCuspFormsBounded
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.CuspidalTestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.CuspFormsFromIsobaric
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.ConjugateDual
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.FiniteComponents
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.InfiniteComponent
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.SameWeight
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open MatrixLatticeDatum in
theorem generalLinearLatticeDatum_holds : GeneralLinearLatticeDatum := by
  intro hSoft hT hM hB hA hAP hSM hG hMS hH h5 E _ _ _ n 𝔅 _ _ _ _ _ A Z l q hE hn
  refine ⟨locallyCompact_archLinearGroup A, locallyCompact_archUnitaryGroup A, ?_⟩
  intro A' ι κ δ _ _ _ _ _ _ _ _ _ S w hSA
  obtain ⟨d⟩ := nonempty_latticeDatum_of_matrixFrame hSoft hT hM q
  exact ⟨d.g, s0 A, latticeDatum_of_weight d l S w hSA (clSmt d S hSA.r) (clCusp d) fun M i I hI => ⟨d.cor,
    matrixLatticeDatum_of_pieces d w hB hA hG hMS hH h5 (fun Pi Pi' _ _ h => SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ hSM hG _ _ Pi Pi' (Filter.Eventually.of_forall h))
      clTriv (clTh d) hI (clLoc d w hI) (clRel d w hI) (clInf d) (clOcc d) (clSame d)⟩⟩
end UnitaryBaseChange
