import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.DiscSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.MainTheorem
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Periods

structure Inputs {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) : Prop where
  bound : Bound.PeriodBound
  approximation : Bound.ExistsApproximation
  seed : MumfordTateTateForms.LG.LevelRing.Seed
  growth : Seeds.LogarithmicGrowth p
  disc : Family.DiscExists
  centre : Family.Varieties.CentreExists ι
  frames : Family.Varieties.TransportsAreFrames ι
  fontaine : Comparison.Fontaine p
  specialisations : Index.SpecialisationsExist
  monodromy : Index.MonodromyExists ι

end MainClauses.AnabelianReciprocity.ProP.Count.Periods
