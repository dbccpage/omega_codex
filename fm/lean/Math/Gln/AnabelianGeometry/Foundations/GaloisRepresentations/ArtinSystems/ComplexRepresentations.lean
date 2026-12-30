import Mathlib

namespace PadicSections.G.RepresentationTraceConjugacy

structure OpenKernelComplexRep (H : Type) [Group H] [TopologicalSpace H] where
  n : ℕ
  r : H →* GL (Fin n) ℂ
  isOpen_ker : IsOpen (r.ker : Set H)

def tr {H : Type} [Group H] {n : ℕ} (r : H →* GL (Fin n) ℂ) (h : H) : ℂ :=
  Matrix.trace ((r h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

def NoInv {H : Type} [Group H] {n : ℕ} (r : H →* GL (Fin n) ℂ) (S : Set H) : Prop :=
  ∀ v : Fin n → ℂ, (∀ s ∈ S, ((r s : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec v = v) →
    v = 0

def IsConjBySubgroup {E : Type} [Group E] (F : Subgroup E) (x y : E) : Prop :=
  ∃ f ∈ F, f * x * f⁻¹ = y

end PadicSections.G.RepresentationTraceConjugacy
