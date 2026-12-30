import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies
import Mathlib.Analysis.Complex.Basic

namespace Grand.Limit

class Divisors (P : Type) where
  majorant : P → ℝ
  units (P) : Submodule ℝ (P → ℝ)
  cone : Set (P → ℝ)
  nonempty (P) : Nonempty P
  majorant_pos (p : P) : 0 < majorant p
  majorant_mem : majorant ∈ cone
  unit_mem {u : P → ℝ} : u ∈ units → u ∈ cone
  exists_le {u : P → ℝ} : u ∈ cone → ∃ M, ∀ p, |u p| ≤ M * majorant p
  add_mem {u v : P → ℝ} : u ∈ cone → v ∈ cone → u + v ∈ cone
  smul_mem {u : P → ℝ} {c : ℝ} : 0 ≤ c → u ∈ cone → c • u ∈ cone
  sup_mem {u v : P → ℝ} : u ∈ cone → v ∈ cone → u ⊔ v ∈ cone
  limit_mem {u : P → ℝ} : (∀ ε > 0, ∃ v ∈ cone, ∀ p, |u p - v p| ≤ ε * majorant p) → u ∈ cone

export Divisors (majorant units majorant_pos)

section
variable {P : Type} [Divisors P] {ι V : Type*} [NormedAddCommGroup V]

@[fun_prop] def IsConvex (u : P → ℝ) : Prop := u ∈ Divisors.cone

structure Dominates (H u : P → ℝ) : Prop where
  convex_add : IsConvex fun p => H p + u p
  convex_sub : IsConvex fun p => H p - u p

def SizeLE (u : P → V) (M : ℝ) : Prop := ∀ p, ‖u p‖ ≤ M * majorant p

def BoundedSize (R : ι → ℝ) (u : ι → P → V) : Prop := ∃ M : ι → ℝ, Bounded R M ∧ ∀ i, SizeLE (u i) (M i)

def NegligibleSize (R : ι → ℝ) (u : ι → P → V) : Prop := ∃ ε : ι → ℝ, Negligible R ε ∧ ∀ i, SizeLE (u i) (ε i)

def NegligibleOn (R : ι → ℝ) (S : ι → Set P) (u : ι → P → V) : Prop :=
  ∃ ε : ι → ℝ, Negligible R ε ∧ ∀ i, ∀ p ∈ S i, ‖u i p‖ ≤ ε i * majorant p

def DominatedSizeLE (u : P → ℝ) (M : ℝ) : Prop := SizeLE u M ∧ ∃ H, SizeLE H M ∧ Dominates H u

def TameLE (k : ℕ) (u : P → ℝ) (M : ℝ) : Prop := ∀ J : ℝ, 1 ≤ J → ∃ v, DominatedSizeLE v (M * J) ∧ SizeLE (fun p => u p - v p) (M / J ^ k)

variable [Module ℝ V]

@[fun_prop] def Tame (u : P → V) : Prop := ∀ (l : V →ₗ[ℝ] ℝ) (k : ℕ), ∃ M, TameLE k (fun p => l (u p)) M

def BoundedTame (R : ι → ℝ) (u : ι → P → V) : Prop :=
  ∀ (l : V →ₗ[ℝ] ℝ) (k : ℕ), ∃ M : ι → ℝ, Bounded R M ∧ ∀ i, TameLE k (fun p => l (u i p)) (M i)

def IsOperation {A : Type*} [Fintype A] (M : ℝ) (u : A → P → ℝ) (w : P → ℝ) : Prop :=
  ∀ p, ∃ c : A → ℝ, (∀ a, |c a| ≤ M) ∧ ∑ a, c a * u a p = w p ∧ ∀ q, ∑ a, c a * u a q ≤ w q

def clip (d x : ℝ) : ℝ := max (-d) (min x d)

end

class Classes (n : outParam ℕ) (P : Type) extends Divisors P where
  Class (P) : Type
  [ring : NormedCommRing Class]
  [algebra : Algebra ℂ Class]
  [complete : CompleteSpace Class]
  [starRing : StarRing Class]
  [starModule : StarModule ℂ Class]
  [normedStar : NormedStarGroup Class]
  root (P) : ℕ
  root_pos (P) : 0 < root
  norm_smul_le (c : ℂ) (x : Class) : ‖c • x‖ ≤ ‖c‖ ^ (root : ℝ)⁻¹ * ‖x‖
  of : (P → ℝ) → Class
  of_add {u v : P → ℝ} : Tame u → Tame v → of (u + v) = of u + of v
  of_smul {u : P → ℝ} (c : ℝ) : Tame u → of (c • u) = (c : ℂ) • of u
  of_unit {u : P → ℝ} : u ∈ units → of u = 0
  star_of {u : P → ℝ} : Tame u → star (of u) = of u
  norm_of (P) : ∃ k C, ∀ u : P → ℝ, Tame u → TameLE k u 1 → ‖of u‖ ≤ C
  apart {k : ℕ} {u : Fin k → P → ℝ} : (∀ i, Tame (u i)) → (∀ i, 0 ≤ u i) → (∀ p, ∃ i, u i p = 0) → ∏ i, of (u i) = 0
  dense (P) : Dense (Algebra.adjoin ℂ (of '' {u | IsConvex u}) : Set Class)
  num : Class →L[ℂ] ℂ
  num_star (x : Class) : num (star x) = star (num x)
  graded {k : ℕ} {u : Fin k → P → ℝ} : (∀ i, Tame (u i)) → k ≠ 2 * n → num (∏ i, of (u i)) = 0
  nonneg {k : ℕ} {D : P → ℝ} {H : Fin k → P → ℝ} : Tame D → 0 ≤ D → (∀ i, IsConvex (H i)) → 0 ≤ (num (of D * ∏ i, of (H i))).re
  nonneg_convex {k : ℕ} {H : Fin k → P → ℝ} : (∀ i, IsConvex (H i)) → 0 ≤ (num (∏ i, of (H i))).re
  sign (P) : ∃ c : ℕ, ∀ (A B : Type) [Fintype A] [Fintype B] (H : P → ℝ) (α : A → ℝ) (D : A → P → ℝ) (u : A → Fin n → P → ℝ)
    (β : B → ℝ) (v : B → Fin n → P → ℝ) (ξ : Class) (N M γ : ℝ), 2 ≤ N → Fintype.card A ≤ N → Fintype.card B ≤ N → N ≤ M → M⁻¹ ≤ γ →
    IsConvex H → SizeLE H M → (∀ a, |α a| ≤ M) → (∀ b, |β b| ≤ M) →
    (∀ a, 0 ≤ D a) → (∀ a, Dominates H (D a)) → (∀ a i, Dominates H (u a i)) → (∀ b i, Dominates H (v b i)) →
    (∀ a, α a ^ 2 * (num (of (D a) * of H ^ (2 * n - 1))).re ≤ γ) → ξ = ∑ b, (β b : ℂ) • ∏ i, of (v b i) →
    ‖of H * ξ - ∑ a, (α a : ℂ) • (of (D a) * ∏ i, of (u a i))‖ ≤ (M ^ c)⁻¹ → -(N ^ c * γ) ≤ (-1) ^ n * (num (ξ ^ 2)).re

attribute [instance_reducible, instance] Classes.ring Classes.algebra Classes.starRing
attribute [instance] Classes.complete Classes.starModule Classes.normedStar

export Classes (Class num num_star root root_pos)

open Classical in
noncomputable def cls {n : ℕ} {P 𝕜 : Type} [Classes n P] [RCLike 𝕜] (u : P → 𝕜) : Class P :=
  if Tame u then Classes.of (fun p => RCLike.re (u p)) + Complex.I • Classes.of fun p => RCLike.im (u p) else 0

end Grand.Limit
