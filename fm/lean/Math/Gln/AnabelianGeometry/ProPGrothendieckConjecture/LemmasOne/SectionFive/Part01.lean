import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.Parts.Part01

namespace ProPGrothendieck.ProPGrothendieckLemmas
theorem shortPathIntegrals_holds : ShortPathIntegrals := fun l K _ c x y x₁ y₁ p l2 q a b d ⟨j, _, u, v⟩ => ShortPathIntegralLemmas.pa_holds l K c x y x₁ y₁ p l2 q a b d ⟨j, v, u⟩
end ProPGrothendieck.ProPGrothendieckLemmas
