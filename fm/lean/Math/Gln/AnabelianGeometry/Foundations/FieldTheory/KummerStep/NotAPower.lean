import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RootMultiplicityNotPower

open Polynomial

variable {F : Type} [Field F] {ι : Type}

theorem mult_prod (s : Finset ι) (c : ι → F) (hc : Set.InjOn c s) (m : ι → ℕ) {i0 : ι}
    (hi0 : i0 ∈ s) : rootMultiplicity (c i0) (∏ i ∈ s, (X - C (c i)) ^ m i) = m i0 := by
  classical
  rw [← Finset.mul_prod_erase s _ hi0]
  have hR : (∏ i ∈ s.erase i0, (X - C (c i)) ^ m i).eval (c i0) ≠ 0 := by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_)
    have := hc hi0 (Finset.mem_of_mem_erase hi) h
    exact (Finset.ne_of_mem_erase hi) this.symm
  have hR0 : (∏ i ∈ s.erase i0, (X - C (c i)) ^ m i) ≠ 0 := fun h => hR (by rw [h, eval_zero])
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hR0),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero (fun h => hR h), add_zero]

theorem mult_pow (x : F) {g : Polynomial F} (hg : g ≠ 0) (k : ℕ) :
    rootMultiplicity x (g ^ k) = k * rootMultiplicity x g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hg) hg), ih]; ring

theorem not_pow (s : Finset ι) (c : ι → F) (hc : Set.InjOn c s) {l : ℕ} (m : ι → ℕ)
    (hm : ∀ i ∈ s, m i < l) {i0 : ι} (hi0 : i0 ∈ s) (hm0 : m i0 ≠ 0) (b : RatFunc F) :
    b ^ l ≠ algebraMap (Polynomial F) (RatFunc F) (∏ i ∈ s, (X - C (c i)) ^ m i) := by
  intro hb
  set P := ∏ i ∈ s, (X - C (c i)) ^ m i
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  have hq : b.denom ≠ 0 := b.denom_ne_zero
  have hq' : algebraMap (Polynomial F) (RatFunc F) b.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hq
  have hn : b * algebraMap _ (RatFunc F) b.denom = algebraMap _ (RatFunc F) b.num :=
    (eq_div_iff hq').mp (RatFunc.num_div_denom b).symm
  have heq : b.num ^ l = P * b.denom ^ l := by
    apply RatFunc.algebraMap_injective F
    rw [map_pow, map_mul, map_pow, ← hn, mul_pow, hb]
  have hp0 : b.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.pos_of_ne_zero hm0 |>.trans_le (Nat.le_of_lt (hm i0 hi0)) |>.ne')] at heq
    exact mul_ne_zero hP0 (pow_ne_zero _ hq) heq.symm
  have h1 := congrArg (rootMultiplicity (c i0)) heq
  rw [rootMultiplicity_mul (mul_ne_zero hP0 (pow_ne_zero _ hq)), mult_prod s c hc m hi0] at h1
  rw [mult_pow _ hp0, mult_pow _ hq] at h1
  have hd : l ∣ m i0 := ⟨rootMultiplicity (c i0) b.num - rootMultiplicity (c i0) b.denom, by
    rw [Nat.mul_sub]; omega⟩
  exact hm0 (Nat.eq_zero_of_dvd_of_lt hd (hm i0 hi0))

end RootMultiplicityNotPower
end G
end PadicSections
