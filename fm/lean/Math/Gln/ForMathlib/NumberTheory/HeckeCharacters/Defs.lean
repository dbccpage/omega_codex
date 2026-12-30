import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MellinTransform
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Gln.ForMathlib.NumberTheory.HeckeCharacters.TotallyPositive.Defs

open scoped Matrix NumberField
open NumberField

noncomputable section

namespace Science.HeckeCharacters

section Eisenstein

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowNorm (g : Matrix ι ι ℝ) (v : ι → ℤ) : ℝ :=
  ‖(WithLp.toLp 2 ((fun i => (v i : ℝ)) ᵥ* g) : EuclideanSpace ℝ ι)‖

def eisensteinTerm (g : Matrix ι ι ℝ) (s : ℂ) (v : ι → ℤ) : ℂ :=
  ((|g.det| : ℝ) : ℂ) ^ s * (rowNorm g v : ℂ) ^ (-(Fintype.card ι * s))

def eisenstein (g : Matrix ι ι ℝ) (s : ℂ) : ℂ :=
  1 / 2 * ∑' v : {v : ι → ℤ // Finset.univ.gcd v = 1}, eisensteinTerm g s v

def maximalParabolic (i : ι) : Subgroup (GL ι ℤ) where
  carrier := {γ | ∀ j, j ≠ i → γ.val i j = 0}
  one_mem' j hj := by simp [hj.symm]
  mul_mem' {a b} ha hb j hj := by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, hb j hj, mul_zero]
    · intro k _ hk
      rw [ha k hk, zero_mul]
    · simp
  inv_mem' {a} ha j hj := by
    have h (k : ι) : a.val i i * (a⁻¹).val i k = (1 : Matrix ι ι ℤ) i k := by
      rw [← a.mul_inv, Matrix.mul_apply, Finset.sum_eq_single i]
      · intro l _ hl
        rw [ha l hl, zero_mul]
      · simp
    have h1 := h i
    have h2 := h j
    rw [Matrix.one_apply_eq] at h1
    rw [Matrix.one_apply_ne hj.symm] at h2
    exact (mul_eq_zero.1 h2).resolve_left (left_ne_zero_of_mul_eq_one h1)

def theta (g : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  ∑' v : ι → ℤ,
    Real.exp (-Real.pi * t * (|g.det| ^ (-(Fintype.card ι : ℝ)⁻¹) * rowNorm g v) ^ 2)

def completedEisenstein₀ (g : Matrix ι ι ℝ) (s : ℂ) : ℂ :=
  mellin ((Set.Ioi 1).indicator (fun t => (theta g t : ℂ) - 1) +
    (Set.Ioo 0 1).indicator fun t => (theta g t : ℂ) - (t ^ (-(Fintype.card ι / 2 : ℝ)) : ℝ))
    (Fintype.card ι * s / 2) / 2

def completedEisenstein (g : Matrix ι ι ℝ) (s : ℂ) : ℂ :=
  completedEisenstein₀ g s - 1 / (Fintype.card ι * s) - 1 / (Fintype.card ι * (1 - s))

end Eisenstein

section Hecke

variable {K : Type*} [Field K]

variable (K) in
abbrev InfinityType : Type _ :=
  ({w : InfinitePlace K // w.IsComplex} → ℤ) × (InfinitePlace K → ℝ)

variable [NumberField K]

open scoped Classical in
def infinityChar (τ : InfinityType K) (x : K) : ℂ :=
  (∏ w : {w : InfinitePlace K // w.IsComplex}, (w.1.embedding x / w.1 x) ^ τ.1 w) *
    ∏ w : InfinitePlace K, (w x : ℂ) ^ (Complex.I * τ.2 w)

variable (K) in
def normType (s : ℝ) : InfinityType K := (0, fun w => s * w.mult)

structure IsHeckeCharacter (q : Ideal (𝓞 K)) (τ : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) :
    Prop where
  norm_eq_one : ∀ a, a ≠ ⊥ → IsCoprime a q → ‖ψ a‖ = 1
  eq_zero : ∀ a, ¬ IsCoprime a q → ψ a = 0
  map_span : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ q → IsTotallyPositive (α : K) →
    ψ (Ideal.span {α}) = infinityChar τ α

abbrev IsRayClassCharacter (q : Ideal (𝓞 K)) (χ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  IsHeckeCharacter q 0 χ

structure IsPrimitiveRayClassCharacter (q : Ideal (𝓞 K)) (χ : Ideal (𝓞 K) →*₀ ℂ) : Prop where
  isRayClassCharacter : IsRayClassCharacter q χ
  eq_of_induced : ∀ q' χ', q' ∣ q → IsRayClassCharacter q' χ' →
    (∀ a, IsCoprime a q → χ' a = χ a) → q' = q

def IndependentModNorm {ι : Type*} [Fintype ι] (τ : ι → InfinityType K) : Prop :=
  ∀ (m : ι → ℤ) (s : ℝ), ∑ j, m j • τ j = normType K s → m = 0

variable (K) in
def idealsUpTo (X : ℝ) : Finset (Ideal (𝓞 K)) := by
  classical exact (Ideal.finite_setOfPred_absNorm_le ⌊X⌋₊).toFinset.erase ⊥

open Ideal in
theorem mem_idealsUpTo {X : ℝ} (hX : 0 ≤ X) {a : Ideal (𝓞 K)} :
    a ∈ idealsUpTo K X ↔ a ≠ ⊥ ∧ (absNorm a : ℝ) ≤ X := by
  simp [idealsUpTo, Nat.le_floor_iff hX]

end Hecke

end Science.HeckeCharacters
