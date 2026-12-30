import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ZetaOperator
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Family
noncomputable section
namespace ArtinSoluble.L.Fam
open ArtinGalois.Z Ultra
variable {p : ℕ} [Fact p.Prime]

def Spectral (B : Z.Base p) (w : Finset ℤ) (H : Subgroup GQ) (S : Set QPlace) (f : Z.Form → ℂ_[p]) : Prop :=
  ∀ (G : Geo B false ∅) (D : Lev G), G.G = H → G.S = S → (∀ σ, Finset.univ.image (G.k σ) = w) →
    ∃ e : D.GradedEndomorphismCoordinates ℂ_[p], (∀ i a a' β, e i a a' β ∈ WittExtendedSubring G.O) ∧ D.Chain (RingHom.id _) e ∧
      ∀ y π, D.OccursInComplex (RingHom.id _) y π → D.Acts (RingHom.id _) e y π (f π)

def Interpolates {B : Z.Base p} {L : LimitField p} {A : Type} [CommRing A] (w : Finset ℤ) (X : Z.Family B L A) : Prop :=
  ∀ S H S' (f : ℕ → Z.Form → ℂ_[p]), IsLevel L S → X.S₀ ⊆ S → Z.IsFieldSeq L.toSubgroup H → Z.IsSetSeq S S' →
    (∀ᶠ m in NatHyperfilter, Spectral B w (H m) (S' m) (f m)) → ∃ a, ∀ x ∈ X.pts, HasLim (fun m => f m (X.π x m)) (x a)

end ArtinSoluble.L.Fam
