import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
namespace ArtinSoluble.L.Fam.LimitFormBaseChange
variable {p : ℕ} [Fact p.Prime] {K : LimitField p}

structure IsUp (π : ℕ → Z.Form) (L : Subgroup (𝔾 p)) (π₁ : ℕ → Z.Form) : Prop where
  field : Z.IsFieldSeq L fun m => (π₁ m).G
  bc : ∀ᶠ m in NatHyperfilter, (π m).IsBC (π₁ m)

def Keeps (ϰ : Ch K) (f : ℕ) (L : Subgroup (𝔾 p)) : Prop :=
  ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ K → ∃ j : K.toSubgroup, j.1 ∈ w.I ∧ ϰ j = 1 ∧ j * g ^ f ∈ L

end ArtinSoluble.L.Fam.LimitFormBaseChange
