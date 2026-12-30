module
public import Gln.AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.AuxiliaryPolynomialUnknowns
public import Gln.AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.NormedLiftTowerDegrees
public import Gln.AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.NormedLiftNonzero
public import Gln.AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.NormedLiftVanishing
public import Gln.AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.NormedLiftForms
public import Gln.AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.TorusAuxiliaryConstruction

@[expose] public section

namespace AbcNumberFields.V.Four

theorem torusAuxiliaryOf_holds : TorusAuxiliaryOf :=
  torusAuxiliaryOfParts_holds auxiliaryUnknown_holds normedLiftTowers_holds normedLiftNeZero_holds
    normedLiftVanishes_holds normedLiftForms_holds

end AbcNumberFields.V.Four
