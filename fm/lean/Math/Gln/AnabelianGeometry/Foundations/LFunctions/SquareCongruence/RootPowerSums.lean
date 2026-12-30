import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem pow_eq_and_ne_zero_of_mem_nthRoots {F : Type} [Field F] (d : ℕ) (α b : F) (hα : α ≠ 0) (hb : b ∈ nthRoots d α) :
    b ^ d = α ∧ b ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0; rw [nthRoots_zero] at hb; simp at hb
  have e : b ^ d = α := (mem_nthRoots hpos).1 hb
  refine ⟨e, ?_⟩
  rintro rfl
  rw [zero_pow hpos.ne'] at e; exact hα e.symm

theorem powerSum_nthRoots₂ {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (d : ℕ) (α : F) (m : ℕ) :
    ps (nthRoots d α) m = if d ∣ m then (d : F) * α ^ (m / d) else 0 := by
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    rw [nthRoots_zero]
    by_cases hm : 0 ∣ m
    · rw [if_pos hm]; simp [ps]
    · rw [if_neg hm]; simp [ps]
  have : NeZero (d : F) := ⟨by exact_mod_cast hd.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F d
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α hd
  rw [hζ.nthRoots_eq hβ]
  have e : ps ((Multiset.range d).map (ζ ^ · * β)) m = β ^ m * ∑ i ∈ Finset.range d, (ζ ^ m) ^ i := by
    unfold ps
    rw [Multiset.map_map, Finset.mul_sum]
    show ((Multiset.range d).map _).sum = ∑ i ∈ Finset.range d, _
    rw [Finset.sum_eq_multiset_sum, Finset.range_val]
    congr 1
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i m, mul_comm]
  rw [e]
  by_cases hm : d ∣ m
  · rw [if_pos hm]
    obtain ⟨k, rfl⟩ := hm
    have h1 : ζ ^ (d * k) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Nat.mul_div_cancel_left k hd, pow_mul, hβ, mul_comm]
  · rw [if_neg hm]
    have hr : ζ ^ m ≠ 1 := fun h' => hm ((hζ.pow_eq_one_iff_dvd m).1 h')
    have hrd : (ζ ^ m) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hg := geom_sum_mul (ζ ^ m) d
    rw [hrd, sub_self] at hg
    have : ∑ i ∈ Finset.range d, (ζ ^ m) ^ i = 0 :=
      (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hr)
    rw [this, mul_zero]

theorem powerSum_finset_sum {F : Type} [CommRing F] {ι : Type} (T : Finset ι) (R : ι → Multiset F) (m : ℕ) :
    ps (∑ x ∈ T, R x) m = ∑ x ∈ T, ps (R x) m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [ps]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp [ps, Multiset.map_add, Multiset.sum_add]

end FunctionFieldLFunctionRoots
end G
end PadicSections
