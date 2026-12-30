import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.TameFrames

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two

open ProP.Bound

theorem dyadicPeriodBound : DyadicPeriodBound := by
  intro K₀ n g l _ Φ dyadic g0 io z x A d Θ good sheet near degree
  obtain ⟨C, bound⟩ := widePeriodBound_of existsCut
    (nearbyConjugatesAgree existsPresentation sameImagesOfPresentation) readingsAgree rankLE
    K₀ n g l Φ (NormalisedTower.wide dyadic) g0 2 io z x A d Θ good (.inr sheet) near degree
  exact ⟨C, fun K _ δ ρ e U q root closed seeded =>
    bound K δ ρ e U q root closed (NormalisedTower.oddSeeded seeded)⟩

end MainClauses.AnabelianReciprocity.ProP.Two
