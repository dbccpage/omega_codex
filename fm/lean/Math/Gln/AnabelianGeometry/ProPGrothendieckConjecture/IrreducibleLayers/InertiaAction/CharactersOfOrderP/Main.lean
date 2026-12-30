import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.CocyclePairEquations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.ValuesOnGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.QuotientCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.Part04

namespace ProPGrothendieck.IR.LogKillsPowerClasses
theorem c_head : (UV ∧ FX ∧ FreeFoxMatrixStatement ∧ FreeFoxMatrixProducts ∧ FreeIrreducibleIffGram ∧ F3) ∧ R1 ∧ FreeTranslateGramDetStatement ∧ T2 ∧ FreeLayerIrreducibilityStatement := ⟨⟨universalStatement_holds, foxVectorStatement_holds, foxMatrixStatement_holds, freeFoxMatrixProducts_of foxVectorStatement_holds, freeIrreducibleIffGram_holds, f3_holds⟩, y_R1, freeTranslateGramDet_holds, t2_of y_R1,
  freeLayerIrreducibility_of_steps (y1_of f2_holds rk_holds) (y2_of f2_holds f3_holds) (g3_of f3_holds freeTranslateGramDet_holds) (t2_of y_R1) y_R3⟩
end ProPGrothendieck.IR.LogKillsPowerClasses
