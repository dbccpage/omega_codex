import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.CanonicalMap.GenerationByDifferentials

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem canonical_map_birational_or_hyperelliptic : CanonicalMapDegree k F := fun hg => by
  refine ⟨canonicalSubfield_eq_top_or_finrank_eq_two hg, fun h hH => canonical_subfield_ne_top_of_hyperelliptic hg hH h, fun hH => ?_⟩
  rcases canonicalSubfield_eq_top_or_finrank_eq_two hg with h | ⟨h2, u, hu⟩
  · exact h
  · exact absurd ⟨u, by rw [← hu]; exact h2⟩ hH

theorem canonicalRatiosGenerate_holds : CanonicalRatiosGenerate k F := fun hg => adjoin_ratios_union_forms_div_dx_eq_top hg

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
