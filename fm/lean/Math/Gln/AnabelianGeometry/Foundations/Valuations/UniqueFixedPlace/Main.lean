import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.FromRankOne
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.RankOne
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.FixedFieldSeparation

namespace PadicSections
namespace G

theorem proPrime_fixes_at_most_one_place (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) (r : ℕ) (hr : r.Prime) (hrp : r ≠ p) :
    ProRFixesAtMostOnePlace E A r :=
  uniqueFixedPlace_of_rankOne_of_separation hS r hr hrp (closurePlacesRankOne_holds p ka E A) (fixedPlacesSeparatedByFixedField_holds p ka E A r)

end G
end PadicSections
