import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
theorem isomorphismGeometricOnHomology_of_scalarOnForms (uk : IsomorphismOnHomologyOfScalar) (fb1 : ScalarOnFormsGeneral) : IsomorphismGeometricOnHomology := fun p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' h h' φ R a b c d e f g i j =>
  uk p Ω P Q M M' h h' φ R a b c d e f g i j (.inl fb1)
theorem metabelian_curve_map_of_lemmas (uk : IsomorphismOnHomologyOfScalar) (fa1 : ScalarOnFormsFullDisc) : ULc := fun p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' h h' φ R a b c d e f g i j w =>
  uk p Ω P Q M M' h h' φ R a b c d e f g i j (.inr ⟨fa1, w⟩)
end ProPGrothendieck.HyperbolicCurves
