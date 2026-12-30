import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Family
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs

namespace ArtinSoluble.C
open Z
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def above (V : Set QPlace) : Set (Place p) := {w | ∃ v ∈ V, ∃ g, toAbsoluteGalois p g = 1 ∧ w = g • Place.ofQ p v}

structure Fits (B : Base p) (star : Bool) (E : ImagQuad p) : Prop where
  field : ∀ g, g ∈ E.E ↔ toAbsoluteGalois p g ∈ B.E
  place : E.v ∈ above p (B.P star)

def KatzTypeMainConjecture (B : Base p) : Prop :=
  ∀ (star : Bool) (E : ImagQuad p), Fits B star E →
  ∀ (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] (x : W →+* Ultra ℂ_[p]),
    Function.Injective x → (∀ a, ¬ IsUnit a → ‖x a‖ < 1) →
    (∀ c : ℕ → WittSubring p, ∃ b, Ultra.HasLim (fun m => (c m : ℂ_[p])) (x b)) →
  ∀ K : LimitField p, K ≤ E.E → (∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) →
  ∀ π : ℕ → Form, IsFieldSeq K.toSubgroup (fun m => (π m).G) → (∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1) →
  ∀ S, IsLevel K S → ∀ ω : K.toSubgroup →ₜ* ℤ_[p]ˣ, (∀ g, ω g ^ 2 = 1) → UnrOut S ω →
    ∃ Θ : Iwasawa W (Cl K.toSubgroup S), B.IsMeas star π S x (fun g => ofZp p (ω g)) (toCl K.toSubgroup S) Θ ∧
      Associated Θ (xiTw W E K S ((Units.map (algebraMap ℤ_[p] W).toMonoidHom).comp ω.toMonoidHom))

end ArtinSoluble.C
