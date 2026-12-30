import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index

abbrev AbsGalois (p : ℕ) [Fact p.Prime] := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

variable {p : ℕ} [Fact p.Prime]

def wildDegree (Γ : Subgroup (AbsGalois p)) (n : ℕ) : ℕ := if n = p then Γ.index else 0

def IsCoboundary (Γ : Subgroup (AbsGalois p)) (c : Γ → Γ → PadicAlgCl p) : Prop :=
  ∃ t : Γ → PadicAlgCl p, IsLocallyConstant t ∧ (∀ σ, t σ ≠ 0) ∧
    ∀ σ τ, c σ τ * t (σ * τ) = t σ * σ.1 (t τ)

def IsCharacter {Γ : Subgroup (AbsGalois p)} {n : ℕ} (a : Γ → ZMod n) : Prop :=
  IsLocallyConstant a ∧ ∀ σ τ, a (σ * τ) = a σ + a τ

variable (p) in
def HilbertSymbolBound (n : ℕ) : Prop :=
  ∀ (Γ : Subgroup (AbsGalois p)) (ζ : PadicAlgCl p) (Z Z' : AddSubgroup (Γ → ZMod n)),
    IsOpen (Γ : Set (AbsGalois p)) → IsPrimitiveRoot ζ n → (∀ σ ∈ Γ, σ ζ = ζ) →
    (∀ a ∈ Z, IsCharacter a) → (∀ b ∈ Z', IsCharacter b) →
    (∀ a ∈ Z, ∀ b ∈ Z', IsCoboundary Γ fun σ τ => ζ ^ (a σ * b τ).val) →
    Finite Z ∧ Finite Z' ∧ Nat.card Z * Nat.card Z' ≤ n ^ (2 + wildDegree Γ n)

variable (p) in
def PowerClassBound : Prop :=
  ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] (ζ : E),
    IsPrimitiveRoot ζ p → Finite (Eˣ ⧸ (powMonoidHom p : Eˣ →* Eˣ).range) ∧
      Nat.card (Eˣ ⧸ (powMonoidHom p : Eˣ →* Eˣ).range) ≤ p ^ (2 + Module.finrank ℚ_[p] E)

end MainClauses.AnabelianReciprocity.PadicSection.Index
