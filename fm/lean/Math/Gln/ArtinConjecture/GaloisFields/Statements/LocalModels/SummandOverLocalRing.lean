import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.SummandComplex
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

def SumAlgL : Prop := ∀ (R : Type) [CommRing R] [Finite R], (Nontrivial R → IsLocalRing R) → ∀ (X : CochainComplex (ModuleCat R) ℕ) (rk : ℕ → ℕ)
  (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (dd : ∀ i, d (i + 1) * d i = 0),
  (∃ m, ∀ i, m < i → rk i = 0) → Nonempty (HomotopyEquiv (toCC rk d dd) X) →
  ∀ (ι κ Ω : Type) (Uops : ι → (X ⟶ X)) (Nops : κ → (X ⟶ X)) (opX : Ω → (X ⟶ X)),
  (∀ a b : ι ⊕ κ, Sum.elim Uops Nops a ≫ Sum.elim Uops Nops b = Sum.elim Uops Nops b ≫ Sum.elim Uops Nops a) →
  (∀ ω, ∃ σ : Equiv.Perm (ι ⊕ κ), (∀ a, (σ a).isLeft = a.isLeft) ∧
    ∀ a, ∃ s : Rˣ, opX ω ≫ Sum.elim Uops Nops (σ a) = (s : R) • (Sum.elim Uops Nops a ≫ opX ω)) →
  ∃ (rk' : ℕ → ℕ) (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R) (dd' : ∀ i, d' (i + 1) * d' i = 0)
    (_ : ∃ m, ∀ i, m < i → rk' i = 0) (t : Ω → ∀ i, Matrix (Fin (rk' i)) (Fin (rk' i)) R) (ht : ∀ ω, IsChain d' (t ω)),
    Matches (toCC rk' d' dd') X ι κ Uops Nops Ω (fun ω => toCCHom rk' d' dd' (t ω) (ht ω)) opX

def Sum3N3 : Prop := OpsIn2 → GalStabIn → OpenFin → FinCc → OpPin → SumAlgL → Sum3
end ArtinGalois.Fam
