import Gln.Functoriality.AdmissibleClasses.IteratedClass.CyclicLifts
import Gln.Functoriality.AdmissibleClasses.IteratedClass.Separation
import Gln.Functoriality.AdmissibleClasses.TensorProducts.StrongMultiplicityOne
import Gln.Functoriality.AdmissibleClasses.TensorProducts.SplitPlaces
import Gln.Functoriality.AdmissibleClasses.TensorProducts.CyclicSteps
import Gln.Functoriality.AdmissibleClasses.TensorProducts.TemperedInduction
import Gln.Functoriality.AdmissibleClasses.SolubleCase.Part06
import Gln.Functoriality.AdmissibleClasses.IteratedClass.ClassProperties
import Gln.Functoriality.AdmissibleClasses.IteratedClass.TemperedSmallRank
namespace AdmissibleClasses.Q
open CharactersWithLocalConditions
theorem strongMultiplicityOneCoprime_holds : StrongMultiplicityOneCoprime := T.strongMultiplicityOneCoprime_of_inputs SolubleTowers.M.I
theorem towerBaseChange_holds : TowerBaseChange := T.towerBaseChangeReduction_holds SolubleTowers.M.I aCa infAa
theorem exact_base_change_spherical_holds : ExactBaseChangeSpherical := T.exact_base_change_spherical_of_supercuspidal SolubleTowers.M.I SolubleTowers.M.Z
theorem classPropertyAscends_holds : ClassPropertyAscends := T.classPropertyAscends_of_open SolubleTowers.M.O
theorem tensorProductAscent_holds : TensorProductAscent := tensorProductAscentReduction_holds strongMultiplicityOneCoprime_holds towerBaseChange_holds solQ (T.step1G SolubleTowers.M.I strongMultiplicityOneCoprime_holds) T.auxiliarySolubleField_holds
theorem upG : Up IsIterationField := tGqUp (T.cyclicStepReduction_holds SolubleTowers.M.I aCa) tensorProductAscent_holds
theorem weakTensorProductOnClass_holds : WeakTensorProductOnClass := weakTensorProductReduction_holds solQ
theorem admissibleFieldsInClass_holds : AdmissibleFieldsInClass := admissibleInClassReduction_holds solQ
theorem solubleArtinOnClass_holds : SolubleArtinOnClass := @P.SO.M.solubleArtinOverTower_holds ⟨IsIterationField, fun _ _ => True⟩
  (@P.NumberFieldClassFrame.mk ⟨IsIterationField, fun _ _ => True⟩ upG (fun k _ h => (admissibleFieldsInClass_holds k ((SolubleTowers.twF.2.2.2.2.2.1 k).1 h)).1) aCa infAa weakTensorProductOnClass_holds)
theorem p2 : LocalSpanOnClass ∧ RealizationComparisonOnClass ∧ T3G ∧ ExactTensorProductOnClass ∧ ExactCyclicLiftOnClass := D.tP2 aCa upG weakTensorProductOnClass_holds solubleArtinOnClass_holds
theorem upP : Up IsRestrictedIterationField := tPqUp aCa upG p2.2.2.2.2 classPropertyAscends_holds
theorem delG : DelG := P.tempered_of_one_place_over_class solQ p2.2.2.1
theorem iteratedClass_properties : E.Cls IsRestrictedIterationField := D.iteratedClass_properties_of_ascent aCa upG weakTensorProductOnClass_holds solubleArtinOnClass_holds upP delG
theorem galoisSeparation_holds : GaloisSeparation := galoisSeparation_of_multiplicityOne strongMultiplicityOneCoprime_holds
theorem mixUp' : MixUp := mixUp galoisSeparation_holds
theorem towerExactLifts_of_alternating (f : E.A5F) (th : E.ThmA IsRestrictedIterationField) : TowerExactLifts := towerExactLifts_of_closedUnderAlternatingSteps aCa p2.2.2.2.2 upP (closedUnderAlternatingSteps_of_ascent f exact_base_change_spherical_holds tensorProductAscent_holds classPropertyAscends_holds upP th) th
end AdmissibleClasses.Q
