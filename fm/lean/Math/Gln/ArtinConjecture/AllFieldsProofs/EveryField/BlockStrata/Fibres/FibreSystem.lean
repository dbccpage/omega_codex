import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.RadicalOrbit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open ArtinAllFields.Ch ArtinAllFields.Cx

section fib
variable (R : Type) {Q : Type} [CommRing R] [AddCommGroup Q] [TopologicalSpace Q]

def fibSub (Λ : AddSubgroup Q) (W₀ : Type) [AddCommGroup W₀] [Module R W₀] : Submodule R (Q → W₀) where
  carrier := {φ | Lc.IsSch Set.univ φ ∧ ∀ l ∈ Λ, ∀ x : Q, φ (x + l) = φ x}
  zero_mem' := ⟨⟨IsLocallyConstant.const 0, HasCompactSupport.zero, Set.subset_univ _⟩, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro φ ψ ⟨⟨h1, h2, -⟩, h3⟩ ⟨⟨k1, k2, -⟩, k3⟩
    exact ⟨⟨h1.add k1, h2.add k2, Set.subset_univ _⟩, fun l hl x => by simp only [Pi.add_apply, h3 l hl x, k3 l hl x]⟩
  smul_mem' := by
    rintro r φ ⟨⟨h1, h2, -⟩, h3⟩
    refine ⟨⟨h1.comp (r • ·), h2.mono ?_, Set.subset_univ _⟩, fun l hl x => by simp only [Pi.smul_apply, h3 l hl x]⟩
    intro x hx
    simp only [Function.mem_support, Pi.smul_apply, ne_eq] at hx ⊢
    exact fun h => hx (by rw [h, smul_zero])

theorem mem_fibSub {Λ : AddSubgroup Q} {W₀ : Type} [AddCommGroup W₀] [Module R W₀] {φ : Q → W₀} :
    φ ∈ fibSub R Λ W₀ ↔ Lc.IsSch Set.univ φ ∧ ∀ l ∈ Λ, ∀ x : Q, φ (x + l) = φ x := Iff.rfl

variable (I : Type) {Δ : Type} [Group Δ] [MulAction Δ I]

def fib (Λ : AddSubgroup Q) (τ : Δ → Q) (W₀ : Type) [AddCommGroup W₀] [Module R W₀] : Sys R Δ I (Q → W₀) :=
  ⟨(· • ·), fun γ φ x => φ (x - τ γ), fun _ => fibSub R Λ W₀, fun _ => ⊥⟩

end fib

def nodupWordCount (g₀ : ℕ) : ℕ := Nat.card {l : List (Fin g₀) // l.Nodup}

end ArtinAllFieldsProofs.StrataBlockAnnihilation
