import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Combinations

namespace PadicSections.G.LinearDisjointFractions

open PadicSections.G.LinearDisjointSpan

set_option linter.unusedSectionVars false

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

variable (L : IntermediateField K Ω) (s : Set F)
  (hm : ∀ i j : s, IsSubfieldCombination L s (i.1 * j.1)) (h1 : IsSubfieldCombination L s 1)

include hm h1 in
theorem isSubfieldCombination_prod {ι : Type} (t : Finset ι) (f : ι → F) (h : ∀ i ∈ t, IsSubfieldCombination L s (f i)) :
    IsSubfieldCombination L s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact isSubfieldCombination_mul L s hm (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def Fr : Subfield F where
  carrier := {x | ∃ d, IsSubfieldCombination L s d ∧ d ≠ 0 ∧ IsSubfieldCombination L s (d * x)}
  mul_mem' := by
    rintro x y ⟨d, hd, hd0, hdx⟩ ⟨e, he, he0, hey⟩
    refine ⟨d * e, isSubfieldCombination_mul L s hm hd he, mul_ne_zero hd0 he0, ?_⟩
    have : d * e * (x * y) = (d * x) * (e * y) := by ring
    rw [this]; exact isSubfieldCombination_mul L s hm hdx hey
  one_mem' := ⟨1, h1, one_ne_zero, by simpa using h1⟩
  add_mem' := by
    rintro x y ⟨d, hd, hd0, hdx⟩ ⟨e, he, he0, hey⟩
    refine ⟨d * e, isSubfieldCombination_mul L s hm hd he, mul_ne_zero hd0 he0, ?_⟩
    have : d * e * (x + y) = (d * x) * e + d * (e * y) := by ring
    rw [this]; exact isSubfieldCombination_add L s (isSubfieldCombination_mul L s hm hdx he) (isSubfieldCombination_mul L s hm hd hey)
  zero_mem' := ⟨1, h1, one_ne_zero, by simpa using isSubfieldCombination_zero L s⟩
  neg_mem' := by
    rintro x ⟨d, hd, hd0, hdx⟩
    refine ⟨d, hd, hd0, ?_⟩
    have : d * -x = (-1 : Ω) • (d * x) := by simp
    rw [this]; exact isSubfieldCombination_smul L s (neg_mem (one_mem L)) hdx
  inv_mem' := by
    rintro x ⟨d, hd, hd0, hdx⟩
    by_cases hx : x = 0
    · subst hx
      simp only [inv_zero]
      exact ⟨1, h1, one_ne_zero, by simpa using isSubfieldCombination_zero L s⟩
    · refine ⟨d * x, hdx, mul_ne_zero hd0 hx, ?_⟩
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]; exact hd

theorem mem_of (y : F) (hy : IsSubfieldCombination L s y) : y ∈ Fr L s hm h1 :=
  ⟨1, h1, one_ne_zero, by simpa using hy⟩

theorem common {n : ℕ} (x : Fin n → F) (hx : ∀ i, x i ∈ Fr L s hm h1) :
    ∃ d, IsSubfieldCombination L s d ∧ d ≠ 0 ∧ ∀ i, IsSubfieldCombination L s (d * x i) := by
  classical
  have hx' : ∀ i, ∃ d, IsSubfieldCombination L s d ∧ d ≠ 0 ∧ IsSubfieldCombination L s (d * x i) := hx
  choose d hd hd0 hdx using hx'
  refine ⟨∏ i, d i, isSubfieldCombination_prod L s hm h1 _ _ fun i _ => hd i,
    Finset.prod_ne_zero_iff.mpr fun i _ => hd0 i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  rw [show d i * (∏ j ∈ Finset.univ.erase i, d j) * x i =
    (∏ j ∈ Finset.univ.erase i, d j) * (d i * x i) by ring]
  exact isSubfieldCombination_mul L s hm (isSubfieldCombination_prod L s hm h1 _ _ fun j _ => hd j) (hdx i)

theorem kl (hs : LinearIndependent Ω (Subtype.val : s → F)) (π : Ω →ₗ[L] L) {n : ℕ}
    (a : Fin n → Ω) (y : Fin n → F) (hy : ∀ i, IsSubfieldCombination L s (y i)) (h0 : ∑ i, a i • y i = 0) :
    ∑ i, ((π (a i) : L) : Ω) • y i = 0 := by
  choose c hc hcy using hy
  have hlc : ∀ b : Fin n → Ω, ∑ i, b i • y i =
      Finsupp.linearCombination Ω (Subtype.val : s → F) (∑ i, b i • c i) := by
    intro b
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.linearCombination_apply, hcy]
  rw [hlc] at h0 ⊢
  have hz : ∑ i, a i • c i = 0 := linearIndependent_iff.mp hs _ h0
  suffices hz' : ∑ i, ((π (a i) : L) : Ω) • c i = 0 by rw [hz', map_zero]
  ext k
  have hk := congrArg (fun f => f k) hz
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
    Pi.zero_apply] at hk ⊢
  have e1 : ∑ i, (⟨c i k, hc i k⟩ : L) • a i = 0 := by
    rw [← hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    simp [mul_comm]
  have e2 := congrArg (fun v => ((π v : L) : Ω)) e1
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at e2
  push_cast at e2
  simpa [mul_comm] using e2

end PadicSections.G.LinearDisjointFractions
