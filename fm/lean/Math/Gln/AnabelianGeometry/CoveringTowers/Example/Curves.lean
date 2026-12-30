import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroup
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

theorem isCurve_and_hasType (K : Type) [Field K] [NumberField K] (Y : AnabelianReciprocityLaw.Extension K) (M : Y.Model K)
    (h : M.C.cusps = ∅) : Y.IsCurve ∧ ∃ g, Y.HasType g 0 := by
  obtain ⟨g, hg⟩ := M.C.exists_hasGenus
  refine ⟨(AnabelianReciprocityLaw.curveIffCurveOver K Y).2 ((AnabelianReciprocityLaw.curveOverIffModel K K Y).2 ⟨M⟩), g, ?_⟩
  simpa [AnabelianReciprocityLaw.FieldCurve.geometricCusps, h] using M.hasType hg

end MainClauses.AnabelianReciprocity.Tower.Example
