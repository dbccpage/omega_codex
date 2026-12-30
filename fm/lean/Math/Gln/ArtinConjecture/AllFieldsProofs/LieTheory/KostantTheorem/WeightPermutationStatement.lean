import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.MultiBlockDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

def KosWtPermJ : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (r n : ℕ) (E : Fin r → Fin n → Fin n → Module.End ℂ V) (ν : Fin r → Fin n → ℤ)
    (v : V) (t : Fin r) (k l : Fin n), (∀ s, GlRel (E s)) → BlocksCommute E → v ≠ 0 → (∀ s m, E s m m v = (ν s m : ℂ) • v) →
    ∃ v' : V, v' ≠ 0 ∧ ∀ s m, E s m m v' = ((if s = t then ν s (Equiv.swap k l m) else ν s m : ℤ) : ℂ) • v'

end ArtinAllFieldsProofs.P3_11
