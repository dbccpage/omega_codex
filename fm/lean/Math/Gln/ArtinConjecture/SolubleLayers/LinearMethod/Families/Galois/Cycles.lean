import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.VolumeDefs
noncomputable section
namespace ArtinSoluble.L.Fam
open Rep
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {A : Type} [CommRing A] [CA.IsCNL A] [PComplete p A]
  (V : MatRep D.GK (ZMod p) A) (b : Bool)

structure GalSys (Θ : ∀ T [Fact (IsLevel D.K.toSubgroup T)], Bool → (edge D.B D.K T).𝔸 A) where
  c : ∀ S [Fact (IsLevel D.K.toSubgroup S)], Bool × Fin (half D.K (ZMod p)) → Chain D.K ((edge D.B D.K S).𝔸 A) (ZMod p)
  lower : ∀ S T [Fact (IsLevel D.K.toSubgroup S)] [Fact (IsLevel D.K.toSubgroup T)] (le : S ⊆ T) k,
    (c T k).map (down D.B le_rfl le (.id A)) = c S k
  indep : ∀ S [Fact (IsLevel D.K.toSubgroup S)], Indep (Iwasawa A (Cl D.K.toSubgroup S)) (edgeRep D V b S) (c S)
  volume : ∀ S [Fact (IsLevel D.K.toSubgroup S)], IsVolume (K := D.K) (D.univ V b S) (c S)
  det : ∀ S [Fact (IsLevel D.K.toSubgroup S)], D.R ⊆ S → (S \ pPlaces p).Nonempty →
    ∃ (M : GModel (K := D.K) (Iwasawa A (Cl D.K.toSubgroup S)) (D.univ V b S) S (S \ pPlaces p) (Fin (half D.K (ZMod p))))
      (e : (Iwasawa A (Cl D.K.toSubgroup S))ˣ), (∀ t, Associated (Θ S t) (M.detAt (algebraMap _ _) fun i => c S (t, i))) ∧
        ∏ t, Θ S t = algebraMap _ _ e.1 * ∏ t, M.detAt (algebraMap _ _) fun i => c S (t, i)

end ArtinSoluble.L.Fam
