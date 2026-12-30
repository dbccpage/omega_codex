import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.Operators
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA

def CanonicalAnticommutationRelations : Prop :=
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (d : ℕ) (j j' : Fin d) (φ : Finset (Fin d) → V) (A : Module.End ℂ V),
    eps j (eps j' φ) = -eps j' (eps j φ) ∧ iota j (iota j' φ) = -iota j' (iota j φ) ∧
    eps j (iota j' φ) + iota j' (eps j φ) = (if j = j' then φ else 0) ∧
    eps j (pw A φ) = pw A (eps j φ) ∧ iota j (pw A φ) = pw A (iota j φ) ∧
    ∀ S, eps j (iota j φ) S = if j ∈ S then φ S else 0) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (a b : ℕ) (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V)
    (φ : Finset (Fin (a * b)) → V),
    dK E φ = ∑ x : Fin a, ∑ y : Fin b, eps (ix x y) (pw (E (Fin.castAdd b x) (Fin.natAdd a y)) φ)

end ArtinAllFieldsProofs.P3_11
