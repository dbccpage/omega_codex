import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CharacterOperations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.UniformiserValue
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Kummer
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.WreathProductKernel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Constancy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SmallSubgroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CorrespondingCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ClosureOfPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Weights
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.LinearIndependence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Words
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.TopologicalGenerators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Roots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Pinnings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.TopWeight
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ExteriorPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.EnoughHighestWeights
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.InnerAutomorphisms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.MaximalTori
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.McMullen
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.GantmacherDeSiebenthal
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ActionOnPinning
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.CliffordSchur
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleRootOrbit
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ComponentElements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.RigidElement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ExtensionByZero
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.NormaliserCosets
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CyclicCase
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.LieGroupCase
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.LieQuotients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.UltrafilterLimit
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.GoursatLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Rigidity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModuloCentre
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModelOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.FirstPart

namespace GeneralLinearForms.Unique
theorem t_ops : St_ops := s_ops
theorem t_value : St_value := s_value
theorem t_kummer : St_kummer := s_kummer t_value
theorem t_generic : St_generic := s_generic
theorem t_const : St_const := s_const t_pair
theorem t_small : St_small := s_small
theorem t_twin : St_twin := s_twin t_ops t_pair t_const t_small
theorem t_strong : St_strong := s_strong t_classes t_const t_twin
theorem t_wt : St_wt := s_wt
theorem t_simple : St_simple := s_simple
theorem t_indep : St_indep := s_indep
theorem t_words : St_words := s_words
theorem t_mono : St_mono := s_mono
theorem t_roots : St_roots := s_roots
theorem t_pin : St_pin := s_pin t_simple t_indep t_roots
theorem t_top : St_top := s_top t_words
theorem t_ext : St_ext := s_ext t_char t_wt
theorem satoTateComponentsRichField_holds : SatoTateAuxiliaryProperty := enough_highest_weights t_top t_ext
theorem t_inner : St_inner := s_inner t_mono t_roots t_pin
theorem t_tori : St_tori := s_tori t_pair t_classes t_mono
theorem mcMullen_theorem : McMullenTheorem := mcMullen_theorem_of_lie_theory t_char t_pair t_classes t_wt t_indep t_words t_pin t_top satoTateComponentsRichField_holds t_tori
theorem gantmacher_de_siebenthal : GantmacherDeSiebenthal := gantmacher_de_siebenthal_by_hunt_of_roots t_roots
theorem t_act : St_act := s_act t_wt t_indep t_words t_roots t_top satoTateComponentsRichField_holds t_inner
theorem t_cliff : St_cliff := s_cliff t_char
theorem t_orbit : St_orbit := s_orbit t_wt t_words t_top satoTateComponentsRichField_holds t_act t_cliff
theorem t_twist : St_twist := s_twist t_inner t_act t_orbit
theorem t_rig : St_rig := s_rig t_wt t_mono t_roots t_pin t_top gantmacher_de_siebenthal t_act t_twist
theorem t_full : St_full := s_full t_char
theorem t_coset : St_coset := s_coset t_char t_cliff t_full
theorem t_cyclic : St_cyclic := s_cyclic t_inner t_cliff t_rig t_full t_coset
theorem t_lie : St_lie := s_lie mcMullen_theorem t_cyclic
theorem t_quot : St_quot := s_quot t_small
theorem t_limit : St_limit := s_limit t_full t_lie t_quot
theorem t_adjoint : St_adjoint := s_adjoint t_full t_limit
theorem t_rigid : St_rigid := s_rigid t_char t_inner
theorem t_same : St_same := s_same t_char t_match t_classes t_strong t_limit t_adjoint t_rigid
theorem modelComparisonOverRationals_holds : ModelComparisonOverRationals := modelComparisonOverRationals_of_numberField modelComparisonOverNumberField_holds

theorem joinUnique : JoinUnique := join_of t_match t_classes t_kummer t_generic t_same modelComparisonOverNumberField_holds modelComparisonOverRationals_holds

end GeneralLinearForms.Unique
