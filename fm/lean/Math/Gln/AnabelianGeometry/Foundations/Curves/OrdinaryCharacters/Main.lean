import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Level
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.LargeOrderCharacters
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.LargeOrderClasses
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.OneModelReduction
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.ModelIndependence
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.OneModel
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.GenericClass
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.TorsionCount
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobi

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem dpE_of (hRy : NoExactFormProperty) (hRd1 : CurvePairFirstProperty) (hCzJ : CzJ) (hLv0 : TowerLevelProperty) (hEx2 : CurveMapExistence) (hDe2 : DerivationStatementTwo)
    (hCa0 : CartierOperatorStatement) (hB1 : B1) (hB2 : B2) (hB3 : B3) (hMdE : MdE) (hDe : DerivationStatement) (hJac : Jac)
    (hKtd : Ktd) (hKtj : Ktj) (hCn : ThetaFunctionFifthStatement) (hS0c : S0c) (hC0 : C0) : DpE :=
  levelCharacters_glue
    (baseLevelCharacters_of_largeOrderCharacters (largeOrderCharacters_of_classesInjOn
      (largeOrderClassesInjOn_of_oneModel
        (large_order_classes_one_model
          (largeOrderClassesJacobianData_of (genericInjOnSection_of hRd1 hRy hKtd hKtj hCa0 abelJacobi_is_morphism)
            (largeOrderPointsAvoidZeros_of hCzJ hCn hS0c hC0) hB1 hB2 hB3 hCa0)
          hMdE hDe hJac)
        (injOnDependsOnlyOnClass_of hEx2 hDe2 hCa0 hB1))
      hLv0))
    normalLevelBelowFiniteSet_holds

end PadicSections.G.Mv
