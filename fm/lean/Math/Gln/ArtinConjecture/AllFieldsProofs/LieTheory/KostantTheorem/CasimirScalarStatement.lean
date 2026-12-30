import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.MultiBlockDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

def CasimirScalarJointIrreducible : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (r n : ℕ) (E : Fin r → Fin n → Fin n → Module.End ℂ V) (lam : Fin r → Fin n → ℤ),
    (∀ t, GlRel (E t)) → BlocksCommute E → IsJointIrreducibleHighestWeight E lam →
    ∀ t, cas (E t) = ((cval (lam t) : ℤ) : ℂ) • (1 : Module.End ℂ V)

end ArtinAllFieldsProofs.P3_11
