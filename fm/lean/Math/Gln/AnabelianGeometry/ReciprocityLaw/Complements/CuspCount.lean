import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Points
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory Schemes

theorem encard_cusps {k : Type} [Field k] [CharZero k] {C : SmoothCurve k} (P : C.Completion)
    {D : FieldCurve k} (G : GenericPoint C.X D) :
    (Set.range fun x : SectionsAndComplements.GeomPoint C.X => x ≫ P.j)ᶜ.encard = D.geometricCusps.ncard :=
  (Points.encard_compl_range (E := ProPGrothendieck.CurvesBelowTowersStatements.GeometricFunctionField D.F) P G rfl (ProPGrothendieck.CurvesBelowTowersStatements.geometricFunctionFieldInclusion D.F) fun _ => rfl).trans
    D.finite_geometricCusps.cast_ncard_eq.symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
