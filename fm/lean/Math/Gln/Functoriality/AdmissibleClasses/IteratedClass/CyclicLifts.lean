import Gln.Functoriality.AdmissibleClasses.IteratedClass.Defs
import Gln.Functoriality.TensorProducts.GlobalIntegral.Main
namespace AdmissibleClasses.Q
theorem arthur_clozel_induction_baseChange : CyclicBaseChange.C.ArthurClozelTotallyComplex fun _ => True := CyclicBaseChange.C.arthur_clozel_induction_baseChange _ (fun k _ _ => FontaineMazurTheory.towerPoleOrdersAllFields_holds k) fun k _ _ => FontaineMazurTheory.towerPoleOrdersAllFields_holds k
theorem aCa : ACa := CyclicBaseChange.C.acAny arthur_clozel_induction_baseChange
theorem infAa : InfAForAllFields := CyclicBaseChange.C.infCharCompatibility_of_arthurClozel CyclicBaseChange.C.SolubleTransferFields.upAny SolubleTowers.M.I SolubleTowers.M.infO arthur_clozel_induction_baseChange SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
end AdmissibleClasses.Q
