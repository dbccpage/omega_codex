import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.PairingForms
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.HeckePairingTransfer
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness
def IsHeckeAlgebraOperator₂ {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (A : (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ)
    (a : (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ) : Prop :=
  ∀ S : ((RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ) → ((RamanujanSelberg.Pl k → Multiset ℂ) → ℂ) → Prop,
    S id (fun _ => 1) →
    (∀ w ∉ Sg, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ i ≤ N,
      S (RamanujanSelberg.hecke w (RamanujanSelberg.blockScalarDiagonal i ϖ)) (fun s => √(RamanujanSelberg.q w) ^ (i * (N - i)) * (s w).esymm i)) →
    (∀ w ∉ Sg, ∀ x ∈ RamanujanSelberg.KO w N, S (fun φ g => φ (g * RamanujanSelberg.finitePlaceEmbedding w x)) (fun _ => 1)) →
    (∀ A a B b, S A a → S B b → S (A + B) (a + b)) →
    (∀ (c : ℂ) A a, S A a → S (c • A) (c • a)) →
    (∀ A a B b, S A a → S B b → S (A ∘ B) (a * b)) → S A a

def HeckeAcrossPairing : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ)
  (A : (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ) (a : (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)),
  0 < N → Sp.Adm Sg F → RamanujanSelberg.IsCuspForm F → IsHeckeAlgebraOperator₂ Sg A a → PairsW (A F) π → PairsW F π ∧ a (RamanujanSelberg.satR π) ≠ 0
end ArtinGalois.AutomorphicHeckeAnalysis.HeckePairingTransfer
