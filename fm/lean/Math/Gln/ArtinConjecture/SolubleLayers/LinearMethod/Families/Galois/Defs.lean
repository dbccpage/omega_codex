import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice
noncomputable section
namespace ArtinSoluble.L.Fam
open Rep
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {A : Type} [CommRing A] [CA.IsCNL A] [PComplete p A]
  (V : MatRep D.GK (ZMod p) A) (b : Bool)

abbrev edgeRep (S : Set (Place p)) [Fact (IsLevel D.K.toSubgroup S)] : MatRep D.K.toSubgroup (ZMod p) ((edge D.B D.K S).𝔸 A) :=
  (D.univ V b S).base _

def IsGalois (Θ : ∀ T [Fact (IsLevel D.K.toSubgroup T)], Bool → (edge D.B D.K T).𝔸 A) : Prop :=
  ∀ S [Fact (IsLevel D.K.toSubgroup S)], D.R ⊆ S → ∃ c : Bool × Fin (half D.K (ZMod p)) → _,
    Indep (Iwasawa A (Cl D.K.toSubgroup S)) (edgeRep D V b S) c ∧
    ∀ T [Fact (IsLevel D.K.toSubgroup T)] (le : S ⊆ T), (T \ pPlaces p).Nonempty →
      ∃ (M : GModel (Iwasawa A (Cl D.K.toSubgroup T)) (edgeRep D V b T) T (T \ pPlaces p) (Fin (half D.K (ZMod p))))
        (c' : Bool × Fin (half D.K (ZMod p)) → _),
        (∀ k, c' k ∈ cycles (edgeRep D V b T) ∧ Chain.map (down D.B le_rfl le (.id A)) (c' k) = c k) ∧
        ∀ t, Associated (Θ T t) (M.det fun i => c' (t, i))

end ArtinSoluble.L.Fam
