import Mathlib

namespace AbsoluteGrothendieck.GaussFields.ScalarCommutators

def rationalSubspace {L C : Type*} [Field L] [Field C] [Algebra L C] (d : ℕ)
    (W : Submodule C (Fin d → C)) : Submodule L (Fin d → L) :=
  (W.restrictScalars L).comap ((Algebra.linearMap L C).compLeft (Fin d))

def stableSubspaceGaloisDescent : Prop :=
  ∀ (d : ℕ) (L C H : Type) [Field L] [Field C] [Algebra L C] [Group H] (ρ : H →* (C ≃+* C)),
    (∀ (h : H) (x : L), ρ h (algebraMap L C x) = algebraMap L C x) →
    (∀ z : C, (∀ h : H, ρ h z = z) → z ∈ Set.range (algebraMap L C)) →
    ∀ W : Submodule C (Fin d → C),
      (∀ (h : H) (v : Fin d → C), v ∈ W → (fun i => ρ h (v i)) ∈ W) →
      Submodule.span C ((fun (u : Fin d → L) (i : Fin d) => algebraMap L C (u i)) ''
          ((rationalSubspace (L := L) d W : Submodule L (Fin d → L)) : Set (Fin d → L))) = W ∧
        Module.finrank L (rationalSubspace (L := L) d W) = Module.finrank C W

end AbsoluteGrothendieck.GaussFields.ScalarCommutators
