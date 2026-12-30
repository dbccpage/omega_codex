import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Subquotients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Chart
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.CharacterCorrespondence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Examples
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.ClosureOperations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Restriction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.PoleOrder
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.CyclotomicMultiplicity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.PurityAndZeros
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.VarietyCohomology
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Composition

namespace GeneralLinearForms.Reciprocity
namespace ArithmeticRepresentations₂
variable (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
theorem base : Base K ℓ := ⟨s_lin, s_chart, fun C j => characterDictionary_of_chart C j (s_chart C j)⟩
theorem zeros : Zeros K ℓ := s_zeros (base K ℓ) (s_pole K) (s_inv (base K ℓ))
theorem cohomologies : SemisimpleCohomologyRepsExist K ℓ := s_cohom (base K ℓ) (s_integers (base K ℓ)) (s_closed (base K ℓ))
end ArithmeticRepresentations₂
open ArithmeticRepresentations₂

theorem galoisSide : GaloisSide := fun K _ _ => ⟨tatePoles (s_pole K) (zeros K) (cohomologies K), fun ℓ _ =>
  ⟨s_examples (base K ℓ), s_closed (base K ℓ), s_restricts (base · ℓ), zeros K ℓ, cohomologies K ℓ,
    fromGeometry (base K ℓ) (s_closed (base K ℓ)) (cohomologies K ℓ) Link.varietiesAreParameters⟩⟩

theorem formSide : AdelicTransferComparison.Transfers → FormSide := fun t => formSide_of t s_pole galoisSide

end GeneralLinearForms.Reciprocity
