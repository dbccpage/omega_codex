import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count
open Filter Matrix Family

abbrev Mat (r : ℕ) (k : Type) := Matrix (Fin r) (Fin r) k

section germs
variable {G k : Type} [Field k] {r : ℕ} (F : Filter G) (ρ ρ' : G → Mat r k)

def IsFull : Prop :=
  ∀ U : Submodule k (Mat r k), (∀ X ∈ U, X.trace = 0) →
    (∀ᶠ σ in F, ∀ X ∈ U, ρ σ * X * (ρ σ)⁻¹ ∈ U) → U = ⊥ ∨ ∀ X : Mat r k, X.trace = 0 → X ∈ U

def IsLinked : Prop :=
  ∃ f : Mat r k ≃ₗ[k] Mat r k, ∀ᶠ σ in F, ∀ X, f (ρ σ * X * (ρ σ)⁻¹) = ρ' σ * f X * (ρ' σ)⁻¹

def shift [Group G] {α : Type} (τ : G) (i : ℕ) (ρ : G → α) (σ : G) : α := ρ ((τ ^ i)⁻¹ * σ * τ ^ i)

end germs

def fixing (S : Set ℂ) : Filter (ℂ ≃+* ℂ) := ⨅ c ∈ S, 𝓟 {σ | σ c = c}

def numberGalois : Filter (ℂ ≃+* ℂ) := fixing {c | IsAlgebraic ℚ c}

section place
variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

def IsLocal (σ : ℂ ≃+* ℂ) : Prop := ∀ z, ‖ι (σ z)‖ = ‖ι z‖

def IsInertial (σ : ℂ ≃+* ℂ) : Prop := IsLocal ι σ ∧ ∀ z, ‖ι z‖ ≤ 1 → ‖ι (σ z) - ι z‖ < 1

def decomposition : Filter (ℂ ≃+* ℂ) :=
  𝓟 {σ | IsLocal ι σ} ⊓ fixing {c | IsAlgebraic ℚ_[p] (ι c)}

end place

variable {g : ℕ}

def algebraicOver (S : Set ℂ) : Set ℂ := {c | IsAlgebraic (IntermediateField.adjoin ℚ S) c}

def IsVarietyOver (S : Set ℂ) (Ω : Mat g ℂ) : Prop :=
  IsPeriodMatrix Ω ∧ ∀ β β', null Ω β / null Ω β' ∈ algebraicOver S

open Classical in
def tate (l : ℕ) [Fact l.Prime] (Ω : Mat g ℂ) (σ : ℂ ≃+* ℂ) : Mat (g + g) ℤ_[l] :=
  if h : ∃ γ, IsTateMatrix (l := l) σ Ω Ω γ then h.choose else 1

structure Summand (Ω : Mat g ℂ) (r : ℕ) where
  incl : Matrix (Fin (g + g)) (Fin r) ℂ
  proj : Matrix (Fin r) (Fin (g + g)) ℂ
  proj_mul_incl : proj * incl = 1
  mem_span : incl * proj ∈ Submodule.span ℂ ((Matrix.map · (Int.cast : ℤ → ℂ)) '' {φ | IsHom Ω Ω φ})
  isAlgebraic_incl : ∀ a b, IsAlgebraic ℚ (incl a b)
  isAlgebraic_proj : ∀ a b, IsAlgebraic ℚ (proj a b)

namespace Summand
variable {Ω : Mat g ℂ} {r l : ℕ} [Fact l.Prime] (R : Summand Ω r) (κ : ℂ ≃+* ℂ_[l])

def block (γ : Mat (g + g) ℤ_[l]) : Mat r ℂ_[l] :=
  R.proj.map κ * γ.map (fun x => algebraMap ℚ_[l] ℂ_[l] x) * R.incl.map κ

def rep (σ : ℂ ≃+* ℂ) : Mat r ℂ_[l] := R.block κ (tate l Ω σ)

def IsCyclotomic (p : ℕ) : Prop :=
  ∃ (φ : Mat (g + g) ℤ) (a N : ℕ) (ζ : ℂ), 0 < a ∧ 0 < N ∧ IsHom Ω Ω φ ∧ IsPrimitiveRoot ζ (p ^ a) ∧
    Polynomial.aeval ((N : ℂ)⁻¹ • φ.map (Int.cast : ℤ → ℂ)) (Polynomial.cyclotomic (p ^ a) ℂ) = 0 ∧
    R.proj * φ.map (Int.cast : ℤ → ℂ) = (N * ζ) • R.proj ∧
    ∀ x, φ.map (Int.cast : ℤ → ℂ) *ᵥ x = (N * ζ) • x ↔ ∃ v, R.incl *ᵥ v = x

def HasBothWeights : Prop := ∀ c : ℂ ≃+* ℂ, periods Ω * R.incl.map c ≠ 0

def IsLocallyDense (τ : ℂ ≃+* ℂ) (e : ℕ) : Prop :=
  IsFull (decomposition κ) (R.rep κ) ∧
    ∀ i, 0 < i → i ≤ e → ¬IsLinked (decomposition κ) (R.rep κ) (shift τ i (R.rep κ))

end Summand

structure Product {a b : ℕ} (Ω : Mat g ℂ) (A : Mat a ℂ) (B : Mat b ℂ) where
  inl : Matrix (Fin (g + g)) (Fin (a + a)) ℤ
  inr : Matrix (Fin (g + g)) (Fin (b + b)) ℤ
  fst : Matrix (Fin (a + a)) (Fin (g + g)) ℤ
  snd : Matrix (Fin (b + b)) (Fin (g + g)) ℤ
  isHom_inl : IsHom A Ω inl
  isHom_inr : IsHom B Ω inr
  isHom_fst : IsHom Ω A fst
  isHom_snd : IsHom Ω B snd
  fst_mul_inl : fst * inl = 1
  snd_mul_inr : snd * inr = 1
  total : inl * fst + inr * snd = 1

end MainClauses.AnabelianReciprocity.ProP.Count
