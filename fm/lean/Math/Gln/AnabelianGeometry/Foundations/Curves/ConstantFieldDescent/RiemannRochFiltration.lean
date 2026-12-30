import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.FractionField
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces

noncomputable section

open Classical

namespace PadicSections.G.RiemannRochFiltration

open PadicSections.B PadicSections.G.ConstantFieldDescentStatement PadicSections.G.LinearCombinations PadicSections.G.FractionField₂ PadicSections.G.DefinableFunctionsPart1 PadicSections.G.OnePlaceRiemannRochSpace

variable {K k Fk : Type} [Field K] [Field k] [Algebra K k] [Field Fk] [Algebra k Fk]
variable {L : IntermediateField K k} {W : ℕ → Fk}

theorem A_at {f : Fk} (hf : f ∈ A L W) : ∃ M₀, ∀ M, M₀ ≤ M → ∃ c : ℕ → k, (∀ l, c l ∈ L) ∧
    f = ∑ l ∈ Finset.range M, c l • W l := by
  obtain ⟨M₀, c, hc, rfl⟩ := hf
  refine ⟨M₀, fun M hM => ⟨fun l => if l < M₀ then c l else 0, fun l => ?_, ?_⟩⟩
  · beta_reduce
    split_ifs
    · exact hc l
    · exact zero_mem _
  · rw [← Finset.sum_range_add_sum_Ico _ hM]
    have h2 : ∑ l ∈ Finset.Ico M₀ M, (if l < M₀ then c l else 0) • W l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      rw [if_neg (by omega), zero_smul]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    simp only [if_pos hl]

theorem A_prod (h0 : W 0 = 1) (hm : ∀ i j, W i * W j ∈ A L W) {ι : Type} (s : Finset ι)
    (f : ι → Fk) (hf : ∀ i ∈ s, f i ∈ A L W) : ∏ i ∈ s, f i ∈ A L W := by
  induction s using Finset.induction_on with
  | empty => simpa using A_one h0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact A_mul hm (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem span_to_A {r : Fk} (hr : r ∈ Submodule.span k (Set.range W)) :
    ∃ T : Finset k, ∀ L : IntermediateField K k, (↑T : Set k) ⊆ L → r ∈ A L W := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨∅, fun L _ => A_W j⟩
  | zero => exact ⟨∅, fun L _ => A_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨T, hT⟩ := hx
    obtain ⟨T', hT'⟩ := hy
    exact ⟨T ∪ T', fun L hL => A_add
      (hT L ((Finset.coe_subset.2 Finset.subset_union_left).trans hL))
      (hT' L ((Finset.coe_subset.2 Finset.subset_union_right).trans hL))⟩
  | smul a x _ hx =>
    obtain ⟨T, hT⟩ := hx
    exact ⟨insert a T, fun L hL => A_smul (hL (by simp))
      (hT L ((Finset.coe_subset.2 (Finset.subset_insert a T)).trans hL))⟩

theorem riemannRochSpace_smul_single_mono {v : HPlace k Fk} {o N : ℤ} (h : o ≤ N) {f : Fk}
    (hf : f ∈ LSp (o • Finsupp.single v (1 : ℤ) : HDiv k Fk)) :
    f ∈ LSp (N • Finsupp.single v (1 : ℤ) : HDiv k Fk) := by
  rw [mem_L_iff] at hf ⊢
  exact ⟨hf.1, fun t ht => (hf.2 t ht).trans ((zpow_le_iff ht).2 (by omega))⟩

end PadicSections.G.RiemannRochFiltration
