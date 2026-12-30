import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzMeasures
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Defs
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.C.Fixed
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System MatRep IsLocalRing

def MeasUnique : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {K : LimitField p} {π : ℕ → Form} {S : Set (Place p)} {W : Type}
    [CommRing W] {x : W →+* Ultra ℂ_[p]} {η : K.toSubgroup →ₜ* ℤ_[p]ˣ}, RankOneKatzMeasure B → Triv B K π → Function.Injective x →
    IsLevel K S → UnrOut S η → ∀ θ θ' : Iwasawa W (Cl K.toSubgroup S),
    B.IsMeas star π S x (fun g => ofZp p (η g)) (toCl K.toSubgroup S) θ →
    B.IsMeas star π S x (fun g => ofZp p (η g)) (toCl K.toSubgroup S) θ' → θ = θ'

def MeasExists : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {K : LimitField p} {π : ℕ → Form} {S : Set (Place p)} {W : Type}
    [CommRing W] (y : W →+* ℂ_[p]), (∀ a : WittSubring p, (a : ℂ_[p]) ∈ y.range) → ∀ {η : K.toSubgroup →ₜ* ℤ_[p]ˣ},
    RankOneKatzMeasure B → Triv B K π → IsFixedField K.toSubgroup → IsLevel K S → (∀ w ∈ S, w.IsFixed) → UnrOut S η →
    ∃ θ : Iwasawa W (Cl K.toSubgroup S),
      B.IsMeas star π S ((algebraMap ℂ_[p] (Ultra ℂ_[p])).comp y) (fun g => ofZp p (η g)) (toCl K.toSubgroup S) θ

end ArtinAllFieldsProofs.C.Fixed
