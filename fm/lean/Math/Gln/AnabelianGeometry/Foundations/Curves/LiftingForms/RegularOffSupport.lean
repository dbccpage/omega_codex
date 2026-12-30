import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.LiftToDiscRing
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

namespace PadicSections
namespace G
namespace Z



open PadicSections.B

theorem regularOfMemRiemannRoch_holds : RegularOfMemRiemannRoch := by
  intro K F _ _ _ hF D f hf V hV
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  have hle : LSp D ≤ V.ring := by
    refine Submodule.span_le.2 ?_
    intro g hg
    have h1 := hg V t ht
    rw [hV, neg_zero, zpow_zero] at h1
    exact (V.1.valuation_le_one_iff g).1 h1
  exact hle hf

end Z
end G
end PadicSections
