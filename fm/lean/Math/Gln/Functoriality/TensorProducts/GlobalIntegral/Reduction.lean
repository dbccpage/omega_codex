import Gln.Functoriality.TensorProducts.AnalyticContinuation.PhragmenLindelof
import Gln.Functoriality.TensorProducts.AnalyticContinuation.DualPoleOrder
import Gln.Functoriality.TensorProducts.ArchimedeanData.Complex
import Gln.Functoriality.TensorProducts.ArchimedeanData.Real
import Gln.Functoriality.TensorProducts.WhittakerFamilies.TowerFunctionalEquation
import Gln.Functoriality.TensorProducts.WhittakerFamilies.TowerClosure
import Gln.Functoriality.TensorProducts.WhittakerFamilies.Averages
import Gln.Functoriality.TensorProducts.GlobalIntegral.Integrand
import Gln.Functoriality.TensorProducts.Padding.Main
import Gln.Functoriality.TensorProducts.RelationToCuspForms.SignChange
import Gln.Functoriality.TensorProducts.WhittakerFamilies.TowerNonorthogonality
import Gln.Functoriality.TensorProducts.LocalTheorem.EqualRanks
namespace FontaineMazurTheory.Z
theorem towerPoleOrdersAllFields_of (h1 : EntireOrderProperties) (h2 : EntireFamilyProperties) (p : PairFamilyClosureProperties) (t : LocalTheoremImplication) (l : UniformLocalImplication) (g : GlobalPoleOrderImplication) (k : LinkB false) : TowerPoleOrdersAllFields :=
  g h1 paddingTheorem_holds globalIntegral_holds (cuspFormRelation_of_signChange k signChangeOfCuspFormRelation_holds) realLocalData_holds complexLocalData_holds (l h1 h2 gCont towerClosure_holds (towerFunctionalEquationUniform_of whittakerFamilyProperties_holds) whittakerFamilyProperties_holds p (nzT towerClosure_holds p)
    (t h1 towerClosure_holds p (peelImplication_holds h1 h2 gCont towerClosure_holds (functionalEquation₃ whittakerFamilyProperties_holds) whittakerFamilyProperties_holds) (dualPoleOrder_implication_holds h1 towerClosure_holds (functionalEquation₃ whittakerFamilyProperties_holds))))
end FontaineMazurTheory.Z
