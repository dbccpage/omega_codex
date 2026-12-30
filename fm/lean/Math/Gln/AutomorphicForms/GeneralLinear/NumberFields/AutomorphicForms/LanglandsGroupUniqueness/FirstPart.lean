import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SeparatingCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CanonicalRelation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.NormalSubgroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ConjugacyClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModelOverNumberField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Corollary

namespace GeneralLinearForms.Unique
theorem t_char : St_char := s_char
theorem t_fin : St_fin := s_fin t_char
theorem t_match : St_match := s_match t_fin
theorem t_pair : St_pair := s_pair t_char
theorem t_classes : St_classes := s_classes t_pair
theorem modelComparisonOverNumberField_holds : ModelComparisonOverNumberField := modelComparisonOverNumberField_of_characters t_char

theorem partOne (c : ∀ (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E) : PartOne := partOne_of c (part_one t_match t_classes modelComparisonOverNumberField_holds)

end GeneralLinearForms.Unique
