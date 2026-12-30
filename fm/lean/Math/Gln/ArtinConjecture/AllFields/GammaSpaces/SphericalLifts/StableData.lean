import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.KanExtension
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.SmashUnit
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.UniversalProperty
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J]

def quotientLiftTensor {X Y Z : Cx p I} (β : X.Tens Y Z) : GammaLiftClass X → GammaLiftClass Y → GammaLiftClass Z :=
  Quotient.map₂ (sa := GammaLift.setoid X) (sb := GammaLift.setoid Y) (sc := GammaLift.setoid Z) (smashProductLift β) fun a a' h b b' k =>
    smashProductLift_map (u := 𝟭 I) β β (a := a) (a' := a') (b := b) (b' := b') h k (.id Z) fun _ _ _ => rfl

variable (p) in
instance stableData : StableData p := dataOf (fun β => quotientLiftTensor β) fun m => (sphericalWittLift m).cls

theorem sph_cls {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} (a : GammaLift X) (b : GammaLift Y) (e f) : Sph u a.cls b.cls e f ↔ GSph a (b.comap u) e f := .rfl

variable (p I J)

theorem kanLaws : KanLaws p I J where
  exists_kan := by
    rintro u X Y ⟨a⟩ f B o x h k l
    obtain ⟨b, s⟩ := GSph.exists_kan a h k l
    exact ⟨b.cls, s⟩
  rigid := by rintro u T X S U ⟨t⟩ ⟨x⟩ ⟨s⟩ ⟨x'⟩ ⟨w⟩ a c e f; exact GSph.rigid

theorem tensLaws : TensLaws p I J where
  map := by rintro u X Y Z X' Y' Z' β β' ⟨a⟩ ⟨b⟩ ⟨a'⟩ ⟨b'⟩ e f g h; exact smashProductLift_map β β'
  comm := by rintro X Y Z β β' ⟨a⟩ ⟨b⟩; exact smashProductLift_comm β β' a b
  assoc := by rintro X Y Z A B W α α' β β' ⟨a⟩ ⟨b⟩ ⟨c⟩; exact smashProductLift_assoc α α' β β' a b c
  one := by rintro U X o β ⟨a⟩; exact smashProductLift_one o β a

theorem wittLaws : WittLaws p I J where
  map m n _ h k := sphericalWittLift_map m n h k
  tens β l m n h := sphericalWittLift_tens (fun β => smashProductLift β) (fun β β' => smashProductLift_map β β') β l m n h

instance stableUniv : Pat.StableUniv p where
  univ := by
    rintro I J _ _ u S T ⟨s⟩ a hS hT ha h
    obtain ⟨t, k⟩ := GSph.univ (fun a => GSph.exists_kan a) s hS hT ha h
    exact ⟨t.cls, k⟩

end ArtinAllFields.GammaSpaceModel
