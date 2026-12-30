import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Calculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.DerivationOnGenerators

namespace ProPGrothendieck.SurfaceGroupOuterActions.A
theorem n1_of (sk : LeadingTermCalculusRules) (gr : WordGrading) (sp : HandleSymplecticLieAlgebra) (nc : NonscalarOffHandleTermExists) (nd : EvenSymplecticOffHandleTerm) : N1 :=
  n1_core (fun p _ X => ⟨(sk p X).1, ⟨fun δ => dw δ, fun δ => ⟨(dw δ).isLinear, fun a t => (freeAlgebraDerivation_mul δ a t).trans (add_comm _ _), dw_generator δ⟩, (sk p X).2.1⟩, (sk p X).2.2.2⟩) gr sp nc nd
end ProPGrothendieck.SurfaceGroupOuterActions.A
