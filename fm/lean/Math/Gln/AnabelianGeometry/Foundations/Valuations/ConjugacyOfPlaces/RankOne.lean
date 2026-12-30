import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.RankOneComparison

namespace PadicSections
namespace G

theorem closurePlacesRankOne_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : ClosurePlacesRankOne p ka E A :=
  fun hS W hW x y hx hy => exists_valuation_pow_lt_of_lt_one hS W hW x y hx hy

end G
end PadicSections
