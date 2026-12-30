import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.RealisationPoints
namespace ArtinAllFields.ComplexKTheory
open CategoryTheory

instance compactSpace_toTop (X : SSet.{0}) [X.Finite] : CompactSpace (SSet.toTop.obj X) := RealisationPoints.compact X
instance t2Space_toTop (X : SSet.{0}) [X.Finite] : T2Space (SSet.toTop.obj X) := RealisationPoints.t2 X
theorem injective_toTop {X Y : SSet.{0}} [Y.Finite] (f : X ⟶ Y) [Mono f] : Function.Injective (SSet.toTop.map f) := RealisationPoints.injective f

end ArtinAllFields.ComplexKTheory
