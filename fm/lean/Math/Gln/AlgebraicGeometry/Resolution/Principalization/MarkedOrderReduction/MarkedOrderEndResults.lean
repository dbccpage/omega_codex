import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialResidualCore
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialStrictTransformResidual
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ResidualGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ResidualOrderBound
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialBoundaryComponents
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialTransformedComponents
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem BlowupMonomialResidual.inputs_unconditional : BlowupMonomialResidual.Inputs.{u} where
  transformed_components := transformed_components_of_isBlowup
  strictTransform_components := components_strictTransform_boundary

theorem geomInputs_complete : GeomInputs.{u} :=
  geomInputs_of_residual
    (OrderRedResidualInputs.of_strictTransform
      (StrictTransformResidualCore.strictTransformResidualInputs
        (BlowupMonomialResidual.strictTransformResidualCoreInputs
          BlowupMonomialResidual.inputs_unconditional)))

theorem isMaxOrderRedSpec_kollarRules_of_orderRed
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (n : ℕ) (A B : Principalization.{u})
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) :
    IsMaxOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).maxOrderFamily A) A :=
  BlowupMonomialResidual.isMaxOrderRedSpec_kollarRules
    BlowupMonomialResidual.inputs_unconditional hres n A B hspec

end Hironaka

end
