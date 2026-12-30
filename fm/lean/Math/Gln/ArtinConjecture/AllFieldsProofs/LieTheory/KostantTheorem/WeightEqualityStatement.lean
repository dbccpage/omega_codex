import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.SingleBlockDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA

def KosFin : Prop :=
  ∀ (a b : ℕ) (lam μ ν : Fin (a + b) → ℤ) (A : Finset (Fin a × Fin b)), Antitone lam →
    (∀ (ξ : Fin (a + b) → ℤ) (σ : Equiv.Perm (Fin (a + b))), Antitone (ξ ∘ σ) →
      ∑ k, ξ k * ν k ≤ ∑ k, ξ (σ k) * lam k) →
    (∀ x, μ (Fin.castAdd b x) = ν (Fin.castAdd b x) - ((Finset.univ.filter fun y => (x, y) ∈ A).card : ℤ)) →
    (∀ y, μ (Fin.natAdd a y) = ν (Fin.natAdd a y) + ((Finset.univ.filter fun x => (x, y) ∈ A).card : ℤ)) →
    ∑ k, rs μ k ^ 2 = ∑ k, rs lam k ^ 2 →
    Multiset.map (rs μ) Finset.univ.val = Multiset.map (rs lam) Finset.univ.val ∧
      A = Finset.univ.filter fun q : Fin a × Fin b => rs μ (Fin.castAdd b q.1) < rs μ (Fin.natAdd a q.2)

end ArtinAllFieldsProofs.P3_11
