import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.FiniteExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TowerFormsPoints

noncomputable section

theorem finiteSetInFiniteExtension_of_in_atEveryPrime (p : ℕ) [Fact p.Prime] (h : InAtEveryPrime p) : FiniteSetInFiniteExtension p := by
  intro n G S hS
  obtain ⟨x0, F, hL, -, hSL, -⟩ := exists_integral_primitive_element₂ G.FF p G.norm_p G.FF le_rfl S hS
  obtain ⟨D, hD⟩ := ((h.hy n 0 G).2.2 _ x0 F hL).1
  have hFL : G.FF ≤ Subfield.closure ((G.FF : Set G.CC) ∪ {x0}) := fun a ha =>
    Subfield.subset_closure (Or.inl ha)
  refine ⟨_, x0, F, hL, D, hSL, hD, fun k => ?_, fun a ha hna => ?_⟩
  · exact ⟨fun a ha b hb => ⟨(hD k).2.1 a ha b hb, (hD k).2.2.1 a ha b hb⟩, (constants_le_gaussField G).trans hFL,
      (hD k).2.2.2.1⟩
  · by_contra hall
    push Not at hall
    exact hna (h.ker p G.CC (G.ext hL) D hD a ha hall)

end

end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
