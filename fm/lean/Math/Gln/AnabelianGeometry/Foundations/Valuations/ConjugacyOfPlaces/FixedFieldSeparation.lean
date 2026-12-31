import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.FixedPlacesAgree

namespace PadicSections
namespace G

theorem fixedPlacesSeparatedByFixedField_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) : FixedPlacesSeparatedByFixedField p ka E A r :=
  fun hS g _ W W' hW hW' hf hf' hinv => place_eq_of_fixed_of_agree_on_fixedField hS g W W' hW hW' hf hf' hinv

end G
end PadicSections
