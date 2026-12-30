import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S S' : SmallScheme₂} {l k : ℕ}
structure ShriekPushforward (Q : P1 S) (B : D Λ Q.A) where
  B' : D Λ Q.P
  e : DerivedArrowOver Q.j 0 B B'
  he : e.IsExt0
  L : D Λ S
  φ : DerivedArrowOver Q.p 0 B' L
  hφ : φ.IsPush
def ShriekPushforward.Map {Q : P1 S} {B C : D Λ Q.A} (x : ShriekPushforward Q C) (y : ShriekPushforward Q B) {m : ℤ} (v : DerivedArrowOver (𝟙 Q.A) m C B)
    (w : DerivedArrowOver (𝟙 S) m x.L y.L) : Prop := ∃ v' : DerivedArrowOver (𝟙 Q.P) m x.B' y.B',
  x.e.comp v' Q.j m = v.comp y.e Q.j m ∧ x.φ.comp w Q.p m = v'.comp y.φ Q.p m
end EtaleCohomologyTheory
