import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
namespace ArtinSoluble.L.Fam
open ArtinGalois.Z (Geo Lev)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {L : LimitField p} {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

def Forms.Patched (X : Forms B W L Λ) (S₀ : Set (Place p)) : Prop := ∃ G₀ : Geo B.toZ false {v | v.char = p},
  ∀ (S T : ℕ → Set QPlace) (h : ∀ m, B.toZ.IsModulus false G₀.G (S m) (T m)), (∀ v, Place.ofSeq p v ∈ S₀ → ∀ᶠ m in NatHyperfilter, v m ∈ S m) →
    ∃ (rk : ℕ → ℕ → ℕ) (j : ℕ → ℕ)
      (D : ∀ m, Lev ({ G₀ with S := S (j m), T := T (j m), mod := h (j m), rk := rk m } : Geo B.toZ false {v | v.char = p}))
      (y : X.pts → ∀ m, (D m).R →+* ℂ_[p]),
      (∀ᶠ m in NatHyperfilter, j m = m) ∧ (∀ x : X.pts, ∀ᶠ m in NatHyperfilter, (D m).OccursInComplex (.id _) (y x m) (X.π x m)) ∧
      ∀ e : ∀ m, (D m).GradedEndomorphismCoordinates ℂ_[p], (∀ᶠ m in NatHyperfilter, (D m).Scal (e m)) → ∃ a, ∀ (x : X.pts) (s : ℕ → ℂ_[p]),
        (∀ᶠ m in NatHyperfilter, (D m).Acts (.id _) (e m) (y x m) (X.π x m) (s m)) → Ultra.HasLim s (x.1 a)

end ArtinSoluble.L.Fam
