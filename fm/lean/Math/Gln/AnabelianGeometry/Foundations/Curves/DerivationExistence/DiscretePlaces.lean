import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.DivisorOfFunction

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem placesDiscrete_holds : PlacesDiscrete := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hM V τ hτ f hf
  haveI := hU.2.2.1
  exact ⟨_, absDivisorC_spec hM.1 hf V τ hτ⟩

end PadicSections.G
