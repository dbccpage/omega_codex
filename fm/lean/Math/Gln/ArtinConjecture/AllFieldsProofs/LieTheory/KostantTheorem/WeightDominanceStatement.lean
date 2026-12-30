import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.MultiBlockDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

def KosWtDomJ : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (r n : ℕ) (E : Fin r → Fin n → Fin n → Module.End ℂ V) (lam ν : Fin r → Fin n → ℤ)
    (v : V), (∀ t, GlRel (E t)) → BlocksCommute E → IsJointIrreducibleHighestWeight E lam → v ≠ 0 → (∀ t k, E t k k v = (ν t k : ℂ) • v) →
    ∀ t, (∀ m : Fin n, ∑ k ∈ Finset.Iic m, ν t k ≤ ∑ k ∈ Finset.Iic m, lam t k) ∧ ∑ k, ν t k = ∑ k, lam t k

end ArtinAllFieldsProofs.P3_11
