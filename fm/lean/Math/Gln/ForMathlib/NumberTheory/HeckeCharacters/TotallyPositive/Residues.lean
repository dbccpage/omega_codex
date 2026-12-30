module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Gln.ForMathlib.NumberTheory.HeckeCharacters.TotallyPositive.Defs

@[expose] public section

open scoped NumberField nonZeroDivisors
open NumberField Filter

namespace Science.HeckeCharacters

variable {K : Type*} [Field K]

variable [NumberField K]

theorem exists_isTotallyPositive_mul {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) (r : 𝓞 K) {x : 𝓞 K}
    (hx : x ≠ 0) : ∃ y : 𝓞 K, y ≠ 0 ∧ y - r ∈ q ∧ IsTotallyPositive ((y : K) * x) := by
  have hM : 0 < Ideal.absNorm q := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hq)
  have hx' : (x : K) ≠ 0 := by simpa using hx
  have h1 : ∀ᶠ k : ℕ in atTop, r + k * (Ideal.absNorm q * x) ≠ 0 := by
    have hi : Function.Injective fun k : ℕ => r + k * (Ideal.absNorm q * x) := fun a b h => by
      simpa [hx, hM.ne'] using h
    rw [← Nat.cofinite_eq_atTop]
    exact hi.tendsto_cofinite.eventually (eventually_cofinite_ne 0)
  have h2 (σ : K →+* ℝ) : ∀ᶠ k : ℕ in atTop,
      0 < σ ((r : K) * x) + k * (Ideal.absNorm q * (σ x * σ x)) := by
    have hp : (0 : ℝ) < Ideal.absNorm q * (σ x * σ x) :=
      mul_pos (by exact_mod_cast hM) (by simpa using hx')
    exact (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const hp)).eventually_gt_atTop 0
  obtain ⟨k, hk1, hk2⟩ := (h1.and (eventually_all.2 h2)).exists
  refine ⟨_, hk1, ?_, fun σ => ?_⟩
  · rw [add_sub_cancel_left]
    exact q.mul_mem_left _ (q.mul_mem_right _ q.absNorm_mem)
  · convert hk2 σ using 1
    simp only [map_add, map_mul, map_natCast, RingOfIntegers.coe_eq_algebraMap]
    ring

end Science.HeckeCharacters
