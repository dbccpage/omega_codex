import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Character

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

variable (n) in
def upperHalfSpace : Set (Matrix n n ℂ) := {τ | τ.IsSymm ∧ (τ.map Complex.im).PosDef}

def denom (γ : Matrix (n ⊕ n) (n ⊕ n) ℤ) (τ : Matrix n n ℂ) : Matrix n n ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def moebius (γ : Matrix (n ⊕ n) (n ⊕ n) ℤ) (τ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (denom γ τ)⁻¹

open Complex in
def complexStructure (τ : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))

section forms
variable {R : Type*} [CommRing R]

def pairing (y z : n ⊕ n → R) : R := ∑ i, (y (.inl i) * z (.inr i) - y (.inr i) * z (.inl i))

def splitForm (y : n ⊕ n → R) : R := ∑ i, y (.inl i) * y (.inr i)

structure IsSimilitude (ν : Rˣ) (u : Matrix (n ⊕ n) (n ⊕ n) R) : Prop where
  pairing_eq : ∀ y z, pairing (u *ᵥ y) (u *ᵥ z) = ν * pairing y z
  two_dvd : ∀ y, 2 ∣ splitForm (u *ᵥ y) - ν * splitForm y

end forms

def realTheta (τ : Matrix n n ℂ) (y : n ⊕ n → ℝ) : ℂ :=
  ∑' m : n → ℤ, letI v : n → ℂ := fun i => m i - y (.inr i)
    e (v ⬝ᵥ τ *ᵥ v / 2 + ∑ i, (v i + y (.inr i) / 2) * y (.inl i))

variable {p : ℕ} [Fact p.Prime]

def theta (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ_[p]) : ℂ :=
  ∑' m : n → ℤ, letI v : n → ℚ := fun i => m i - fract (y (.inr i))
    e ((fun i => (v i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (v i : ℂ)) / 2) *
      stdChar p (∑ i, ((v i : ℚ_[p]) + y (.inr i) / 2) * y (.inl i))

def act (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y : n ⊕ n → ℚ_[p]) : n ⊕ n → ℚ_[p] :=
  u.map ((↑) : ℤ_[p] → ℚ_[p]) *ᵥ y

def IsMarking (ψ : ℚ_[p] → ℂ) (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) : Prop :=
  ∃ ν : ℤ_[p]ˣ, IsSimilitude ν u ∧ ∀ t, ψ t = stdChar p ((ν : ℤ_[p]) * t)

structure HasPeriod (ψ : ℚ_[p] → ℂ) (ϑ : (n ⊕ n → ℚ_[p]) → ℂ) (τ : Matrix n n ℂ)
    (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) : Prop where
  mem : τ ∈ upperHalfSpace n
  marking : IsMarking ψ u
  eq : ∃ κ : ℂ, ∀ y, ϑ y = κ * theta τ (act u y)

def IsThetaNull (ψ : ℚ_[p] → ℂ) (ϑ : (n ⊕ n → ℚ_[p]) → ℂ) : Prop := ∃ τ u, HasPeriod ψ ϑ τ u

def IsThetaFamily {R : Type*} [CommRing R] (ψ : ℚ_[p] → R) (θ : (n ⊕ n → ℚ_[p]) → R) : Prop :=
  ∀ x : R →+* ℂ, IsThetaNull (x ∘ ψ) (x ∘ θ)

end MainClauses.AnabelianReciprocity.Forms.Siegel
