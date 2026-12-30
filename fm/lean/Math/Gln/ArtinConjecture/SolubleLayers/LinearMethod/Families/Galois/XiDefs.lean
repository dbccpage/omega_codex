import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.RankOneDefs
noncomputable section
namespace ArtinSoluble.L.Fam
open C.Gal
variable {p : ℕ} [Fact p.Prime] (D : Setting p) (A : Type) [CommRing A] [CA.IsCNL A] [PComplete p A] (b : Bool) (S : Set (Place p))

def sgn : D.K.toSubgroup →* ℤˣ := cond b (D.ω.comp (Subgroup.subtype _)) 1

abbrev universalBranchRep : MatRep D.K.toSubgroup Unit (Iwasawa A (Cl D.K.toSubgroup S)) :=
  .ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp (sgn D b) * C.universalChar A D.K.toSubgroup S)

variable {A} [Fact (IsLevel D.K.toSubgroup S)]

structure IsXi (Θ : ∀ T [Fact (IsLevel D.K.toSubgroup T)], (edge D.B D.K T).𝔸 A) {n : ℕ} (c : Fin n → 𝔾 p →₀ (edge D.B D.K S).𝔸 A) : Prop where
  card : n = D.K.toSubgroup.index / 2
  indep : ∀ (κ : Type) [Field κ] [Algebra (Iwasawa A (Cl D.K.toSubgroup S)) κ] (f : (edge D.B D.K S).𝔸 A →+* κ),
    (∀ a : Iwasawa A (Cl D.K.toSubgroup S), f (algebraMap _ _ a) = algebraMap _ _ a) →
    Indep (Iwasawa A (Cl D.K.toSubgroup S)) ((universalBranchRep D A b S).base κ) (pPlaces p) fun i => (c i).mapRange f f.map_zero
  det : ∀ T [Fact (IsLevel D.K.toSubgroup T)] (le : S ⊆ T), ∀ z ∈ T \ pPlaces p,
    ∃ (c' : Fin n → 𝔾 p →₀ (edge D.B D.K T).𝔸 A) (Δ : (Fin n → 𝔾 p) → Iwasawa A (Cl D.K.toSubgroup T)),
      (∀ i g, down D.B le_rfl le (.id A) (c' i g) = c i g) ∧ IsGal (Iwasawa A (Cl D.K.toSubgroup T)) (universalBranchRep D A b T) T (T \ pPlaces p) z Δ ∧
      Associated (Θ T) (app (algebraMap _ _ ∘ Δ) c')

end ArtinSoluble.L.Fam
