module

public import Gln.AbcConjecture.Foundations.Places.Heights
public import Gln.AbcConjecture.Foundations.Places.FiltrationHeights
public import Gln.AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
public import Gln.AbcConjecture.Foundations.Places.FiberAdditivity
public import Gln.AbcConjecture.Foundations.Places.Real.Existence
import Gln.AbcConjecture.Foundations.Places.TwistBound
import Gln.AbcConjecture.Foundations.Places.FiberBounds.NodeFibers
import Gln.AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation
import Gln.AbcConjecture.Foundations.Places.FiberBounds.Contact
import Gln.AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound

@[expose] public section

open Filter
namespace AbcFoundations.Degree
variable {A : Arith} (d : Degree A)

theorem exists_heightLaws : ∃ C, d.HeightLaws C := by
  have h : ∀ᶠ C in atTop, d.HeightLaws C := by
    filter_upwards [eventually_ge_atTop 0, d.party_eventually_heightBound, d.boxLaw, d.twistGainLaw, d.fiberHeightLaw, d.twistedFiberLaw, d.goodReductionLaw, d.nodeLaw,
      d.contactLaw, d.abcPointLaw] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists

end AbcFoundations.Degree
