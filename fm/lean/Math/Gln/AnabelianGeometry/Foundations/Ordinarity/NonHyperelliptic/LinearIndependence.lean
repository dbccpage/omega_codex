import Mathlib

namespace PadicSections
namespace O

variable {F : Type*} [Field F]

theorem linearIndependent_of_valuation_diagonal {k : Type*} [Field k] [Algebra k F] (E : IntermediateField k F) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Vs : ι → ValuationSubring F) (r : ι → F) (i₀ : ι)
    (hag : ∀ i, ∀ e ∈ E, e ∈ Vs i₀ ↔ e ∈ Vs i)
    (hdiag : ∀ i, (Vs i).valuation (r i) = 1)
    (hoff : ∀ i j, i ≠ j → (Vs j).valuation (r i) < 1) : LinearIndependent E r := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i1, hi1⟩ := hne
  set c : ι → F := fun i => ((g i : E) : F) with hcdef
  have hcE : ∀ i, c i ∈ E := fun i => (g i).2
  have hsum : ∑ i, c i * r i = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have hc1 : c i1 ≠ 0 := by
    intro h; apply hi1; exact Subtype.ext h
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => (Vs i₀).valuation (c i))
    ⟨i1, Finset.mem_univ _⟩
  have hcj : c j ≠ 0 := by
    intro h
    have h1 := hj i1 (Finset.mem_univ _)
    simp only [h, map_zero] at h1
    exact hc1 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le'))
  set e : ι → F := fun i => c i / c j with hedef
  have heV : ∀ i, (Vs j).valuation (e i) ≤ 1 := by
    intro i
    rw [ValuationSubring.valuation_le_one_iff]
    refine (hag j _ (div_mem (hcE i) (hcE j))).1 ?_
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le'
  have hsum2 : ∑ i, e i * r i = 0 := by
    have : ∑ i, e i * r i = (∑ i, c i * r i) / c j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hedef]; ring
    rw [this, hsum, zero_div]
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => e i * r i) (Finset.mem_univ j)
  rw [hsum2] at hsplit
  have hej : e j = 1 := div_self hcj
  have hEq : r j = -(∑ i ∈ Finset.univ.erase j, e i * r i) := by
    rw [eq_neg_iff_add_eq_zero]
    have := hsplit
    simp only [hej, one_mul] at this
    exact this
  have key : ∀ i ∈ Finset.univ.erase j, (Vs j).valuation (e i * r i) < 1 := by
    intro i hi
    rw [map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le (hoff i j (Finset.ne_of_mem_erase hi)) (heV i)
  have hlt := Valuation.map_sum_lt (Vs j).valuation one_ne_zero key
  rw [← Valuation.map_neg, ← hEq, hdiag j] at hlt
  exact lt_irrefl _ hlt

end O
end PadicSections
