module

public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement
public import Gln.AbelianVarieties.ThetaHeight.JacobiReduction
public import Gln.AbelianVarieties.ThetaHeight.MinkowskiReduction

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem minkowskiReduction_holds : MinkowskiReduction :=
  ThetaHeightTheory.Fresh.minkowski_of_jacobi ThetaHeightTheory.Fresh.jacobi_holds

end AbcNumberFields.ThetaHeights
