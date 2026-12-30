import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G
namespace Sa

open Classical

noncomputable section

abbrev Pt {R : Type} [Field R] (l : R) : Type := (⟨0, -(1 + l), 0, l, 0⟩ : WeierstrassCurve R).toAffine.Point
def HasAffineCoordinates {R : Type} [Field R] {l : R} (P : Pt l) (x y : R) : Prop := ∃ h, P = .some (x := x) (y := y) h

end

end Sa
end G
end PadicSections
