import Mathlib

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.NoncuspidalSpectrum
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {R : Type} [CommRing R] [Algebra ℂ R]

def NormalAct (ρ : R →ₐ[ℂ] (V →L[ℂ] V)) : Prop :=
  (∀ h h', Commute (ρ h) (ρ h') ∧ Commute (ρ h) (star (ρ h'))) ∧
  ∃ s : ℕ → R, Algebra.adjoin ℂ (Set.range s) = ⊤

def JSp (ρ : R →ₐ[ℂ] (V →L[ℂ] V)) (S : V →L[ℂ] V) (x : R →ₐ[ℂ] ℂ) (lam : ℂ) : Prop :=
  ∀ (F : Finset R) (ε : ℝ), 0 < ε → ∃ u : V, ‖u‖ = 1 ∧ (∀ h ∈ F, ‖ρ h u - x h • u‖ < ε) ∧ ‖S u - lam • u‖ < ε

def Present (ρ : R →ₐ[ℂ] (V →L[ℂ] V)) (Tst : Set (V →L[ℂ] V)) (x : R →ₐ[ℂ] ℂ) : Prop :=
  ∃ g ∈ Tst, ∃ lam : ℝ, 0 < lam ∧ JSp ρ (star g * g) x lam

def Far (c : R → ℕ) (Z : Set (R →ₐ[ℂ] ℂ)) (x : R →ₐ[ℂ] ℂ) : Prop :=
  ∀ A : ℝ, ∃ h : R, x h = 1 ∧ ∀ z ∈ Z, ‖z h‖ < Real.exp (-(A * c h))

def L4 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (R : Type) [CommRing R] [Algebra ℂ R]
    (ρ : R →ₐ[ℂ] (V →L[ℂ] V)) (c : R → ℕ) (g : V →L[ℂ] V) (x : R →ₐ[ℂ] ℂ),
    NormalAct ρ → (∀ h, ‖ρ h‖ ≤ Real.exp (c h)) → (∀ h, Commute g (ρ h) ∧ Commute g (star (ρ h))) →
    Far c {z | ∃ lam : ℝ, Real.exp (-2) ≤ lam ∧ JSp ρ (star g * g) z lam} x →
    ∀ A : ℕ, 1 ≤ A → ∃ h : R, x h = 1 ∧ ‖ρ h * g ^ (2 * A * c h)‖ ≤ Real.exp (-((A : ℝ) * c h))

def L4S : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (R : Type) [CommRing R] [Algebra ℂ R]
    (ρ : R →ₐ[ℂ] (V →L[ℂ] V)) (g : V →L[ℂ] V), NormalAct ρ →
    (∀ h, Commute g (ρ h) ∧ Commute g (star (ρ h))) → ∀ (h : R) (n : ℕ) (B : ℝ),
    (∀ z lam, JSp ρ (star g * g) z lam → ‖z h‖ ^ 2 * ‖lam‖ ^ n ≤ B) →
    ‖ρ h * g ^ n‖ ^ 2 ≤ B

def OperatorLemmaOfSpectralBound : Prop := L4S → L4

end ArtinGalois.NoncuspidalSpectrum

end
