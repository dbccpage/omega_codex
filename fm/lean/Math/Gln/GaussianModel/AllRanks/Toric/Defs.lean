import Mathlib

noncomputable section

namespace Grand

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E']

variable (E) in
abbrev Val := E →+ ℝ

def IsPolytope (D : Val E → ℝ) : Prop := ∃ (s : Finset E) (h : s.Nonempty), D = fun G : Val E => s.sup' h G

def IsToric (D : Val E → ℝ) : Prop := ∃ P Q, IsPolytope P ∧ IsPolytope Q ∧ D = P - Q

def Toric.Dominates (H u : Val E → ℝ) : Prop := IsPolytope (H + u) ∧ IsPolytope (H - u)

open MvPolynomial in
inductive Toric.Relation : MvPolynomial (Val E → ℝ) ℝ → Prop
  | junk {D} : ¬IsToric D → Relation (X D)
  | add {D D'} : IsToric D → IsToric D' → Relation (X (D + D') - X D - X D')
  | unit (φ : E) : Relation (X fun G => G φ)
  | apart {k : ℕ} (D : Fin k → Val E → ℝ) : (∀ i, IsToric (D i)) → (∀ i, 0 ≤ D i) → (∀ G, ∃ i, D i G = 0) → Relation (∏ i, X (D i))

variable (E) in
def Chow : Type := MvPolynomial (Val E → ℝ) ℝ ⧸ Ideal.span {p | Toric.Relation (E := E) p}

instance : CommRing (Chow E) := inferInstanceAs (CommRing (_ ⧸ _))

instance : Algebra ℝ (Chow E) := inferInstanceAs (Algebra ℝ (_ ⧸ _))

@[irreducible] def Chow.of (D : Val E → ℝ) : Chow E := Ideal.Quotient.mk _ (MvPolynomial.X D)

open Chow (of)

variable (E) in
structure Numbers (d : ℕ) where
  num : Chow E →ₗ[ℝ] ℝ
  graded {k : ℕ} (D : Fin k → Val E → ℝ) : k ≠ d → num (∏ i, of (D i)) = 0
  nonneg {k : ℕ} {D : Val E → ℝ} {P : Fin k → Val E → ℝ} : 0 ≤ D → (∀ i, IsPolytope (P i)) → 0 ≤ num (of D * ∏ i, of (P i))

def Numbers.Signed {n : ℕ} (Y : Numbers E (2 * n)) : Prop :=
  ∃ c : ℝ, ∀ (H : Val E → ℝ) (ξ : Chow E) (A : Type) [Fintype A] (α : A → ℝ) (D : A → Val E → ℝ) (u : A → Fin n → Val E → ℝ),
    IsPolytope H → ξ ∈ Submodule.span ℝ {x | ∃ v : Fin n → Val E → ℝ, (∀ i, Toric.Dominates H (v i)) ∧ ∏ i, of (v i) = x} →
    (∀ a, 0 ≤ D a) → (∀ a, Toric.Dominates H (D a)) → (∀ a i, Toric.Dominates H (u a i)) →
    of H * ξ = ∑ a, α a • (of (D a) * ∏ i, of (u a i)) →
    -c * (∑ a, |α a| * √(Y.num (of (D a) * of H ^ (2 * n - 1)))) ^ 2 ≤ (-1) ^ n * Y.num (ξ ^ 2)

end Grand
