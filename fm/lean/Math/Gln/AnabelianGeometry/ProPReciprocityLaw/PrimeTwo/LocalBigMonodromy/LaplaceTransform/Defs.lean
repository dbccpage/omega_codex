import Mathlib

set_option autoImplicit false

noncomputable section

open PowerSeries
open scoped Nat

namespace MainClauses.AnabelianReciprocity.ProP.Two.Laplace

variable {P K : Type} [NormedField K] [CharZero K] (ω : P → K)

def expSeries (a : K) : K⟦X⟧ := rescale a (exp K)

def moment (n : ℕ) (f : K⟦X⟧) : K := n ! * coeff n f

structure IsExpansion (ε C : ℝ) (f : K⟦X⟧) (F : P →₀ K⟦X⟧) : Prop where
  sum_eq : F.sum (fun y g => expSeries (ω y) * g) = f
  norm_le : ∀ y n, ‖moment n (F y)‖ ≤ C * ε ^ n

def HasBound (ε C : ℝ) (f : K⟦X⟧) : Prop := ∃ F, IsExpansion ω ε C f F

def IsAnalytic (f : K⟦X⟧) : Prop := ∀ ε > 0, ∃ C, HasBound ω ε C f

def IsSmooth (ε : ℝ) (θ : P → K) : Prop := ∀ x y, ‖ω x - ω y‖ ≤ ε → θ x = θ y

def HasIntegral (θ : P → K) (f : K⟦X⟧) (x : K) : Prop :=
  ∃ ε > 0, ∃ C F, IsSmooth ω ε θ ∧ IsExpansion ω ε C f F ∧
    F.sum (fun y g => θ y * constantCoeff g) = x

open Classical in
def integral (θ : P → K) (f : K⟦X⟧) : K :=
  if h : ∃ x, HasIntegral ω θ f x then h.choose else 0

end MainClauses.AnabelianReciprocity.ProP.Two.Laplace
