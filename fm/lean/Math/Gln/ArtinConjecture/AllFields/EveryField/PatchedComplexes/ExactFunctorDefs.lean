import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Function
variable {p N M : ℕ} [Fact p.Prime] {K R R' H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [CommRing R'] (X : Side p K) {S T Q : Set (Pl K)}

variable (T) in
def IsAt (V : Rep.{0} R (GA K N)) : Prop := IsSmoothRep V ∧ ∀ g, V.ρ (part T g) = V.ρ g

def Blk.Inv (B : Blk N M K) (A : Set (Pos K)) : Prop := ∀ F a b g t, B.IsTri X b g t → X.pos F a ∈ A → X.pos F (a * b) ∈ A

variable (T) in
structure IsEx (Φ : Rep.{0} R (GA K M) ⥤ ArtinAllFields.OperatorCalculus.Cx R) : Prop where
  linear : Φ.Linear R
  nonpos : ∀ V, ∀ i > 0, Subsingleton ((Φ.obj V).X i)
  free : ∀ V, IsMod T V → ∀ i, Module.Free R ((Φ.obj V).X i)
  exact : ∀ {U V W : Rep.{0} R (GA K M)} (f : U ⟶ V) (g : V ⟶ W), IsAt T U → IsAt T V → IsAt T W → Exact f.hom g.hom → ∀ i, Exact ((Φ.map f).f i).hom ((Φ.map g).f i).hom

end ArtinAllFields.EF.Sh
