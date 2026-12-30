import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.MultiBlockDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

def KosTrJ : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (r a b : ℕ) (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (lam μ : Fin r → Fin (a + b) → ℤ) (φ : Finset (Fin (r * (a * b))) → V),
    (∀ t, GlRel (E t)) → BlocksCommute E → IsJointIrreducibleHighestWeight E lam → φ ≠ 0 →
    (∀ t x, GxM E t x x φ = (μ t (Fin.castAdd b x) : ℂ) • φ) → (∀ t y, GyM E t y y φ = (μ t (Fin.natAdd a y) : ℂ) • φ) →
    ∀ t, ∑ k, μ t k = ∑ k, lam t k

end ArtinAllFieldsProofs.P3_11
