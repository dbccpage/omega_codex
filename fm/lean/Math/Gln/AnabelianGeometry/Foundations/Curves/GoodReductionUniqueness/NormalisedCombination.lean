import Mathlib

noncomputable section
namespace PadicSections
namespace G

theorem exists_basis_combination_of_mem_adjoin {k A F L : Type} [Field k] [Field A] [Algebra k A] [Field F] [Algebra A F]
    [Field L] [Algebra k L] [Algebra L F]
    (hkc : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (p : F) (hp : p ∈ Algebra.adjoin A (Set.range (algebraMap L F))) :
    ∃ c : Module.Basis.ofVectorSpaceIndex k L →₀ A,
      p = c.sum fun i a => algebraMap A F a * algebraMap L F (Module.Basis.ofVectorSpace k L i) := by
  classical
  set e := Module.Basis.ofVectorSpace k L
  have hcl : (Submonoid.closure (Set.range (algebraMap L F)) : Set F) = Set.range (algebraMap L F) := by
    apply le_antisymm
    · have : Submonoid.closure (Set.range (algebraMap L F)) ≤ (algebraMap L F).rangeS.toSubmonoid :=
        Submonoid.closure_le.2 (fun x hx => by
          obtain ⟨y, rfl⟩ := hx; exact ⟨y, rfl⟩)
      intro x hx
      obtain ⟨y, hy⟩ := this hx
      exact ⟨y, hy⟩
    · exact Submonoid.subset_closure
  have hp' : p ∈ Submodule.span A (Set.range (algebraMap L F)) := by
    have h0 : p ∈ Subalgebra.toSubmodule (Algebra.adjoin A (Set.range (algebraMap L F))) := hp
    rw [Algebra.adjoin_eq_span, hcl] at h0
    exact h0
  clear hp
  induction hp' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ℓ, rfl⟩ := hx
    refine ⟨(e.repr ℓ).mapRange (algebraMap k A) (map_zero _), ?_⟩
    rw [Finsupp.sum_mapRange_index (fun i => by simp)]
    conv_lhs => rw [← e.linearCombination_repr ℓ, Finsupp.linearCombination_apply]
    unfold Finsupp.sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [Algebra.smul_def, map_mul, hkc]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨cx, rfl⟩ := hx
    obtain ⟨cy, rfl⟩ := hy
    refine ⟨cx + cy, ?_⟩
    rw [Finsupp.sum_add_index' (fun i => by simp) (fun i a b => by rw [map_add, add_mul])]
  | smul a x _ hx =>
    obtain ⟨cx, rfl⟩ := hx
    refine ⟨a • cx, ?_⟩
    rw [Finsupp.sum_smul_index' (fun i => by simp)]
    unfold Finsupp.sum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact Algebra.smul_def _ _

theorem exists_const_mul_normalised_combination {A F L ι : Type} [Field A] [Field F] [Algebra A F] [Field L] [Algebra L F]
    (O : ValuationSubring A) (e : ι → L) (c : ι →₀ A)
    (hp0 : (c.sum fun i a => algebraMap A F a * algebraMap L F (e i)) ≠ 0) :
    ∃ (a0 : A) (s : Finset ι) (d : ι → O) (i0 : ι), a0 ≠ 0 ∧ i0 ∈ s ∧ d i0 = 1 ∧
      (c.sum fun i a => algebraMap A F a * algebraMap L F (e i)) =
        algebraMap A F a0 * ∑ i ∈ s, algebraMap A F (d i : A) * algebraMap L F (e i) := by
  classical
  have hne : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hp0
    unfold Finsupp.sum
    rw [h, Finset.sum_empty]
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image c.support (fun i => O.valuation (c i)) hne
  have ha0 : c i0 ≠ 0 := Finsupp.mem_support_iff.1 hi0
  have hdO : ∀ i, c i / c i0 ∈ O ∨ i ∉ c.support := by
    intro i
    by_cases hi : i ∈ c.support
    · left
      rw [← O.valuation_le_one_iff, map_div₀]
      have h0 : O.valuation (c i0) ≠ 0 := by
        rw [Ne, Valuation.zero_iff]; exact ha0
      exact div_le_one_of_le₀ (hmax i hi) zero_le'
    · right; exact hi
  refine ⟨c i0, c.support, fun i => if h : i ∈ c.support then
    ⟨c i / c i0, (hdO i).resolve_right (fun h' => h' h)⟩ else 0, i0, ha0, hi0, ?_, ?_⟩
  · apply Subtype.ext
    simp [hi0, div_self ha0]
  · unfold Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only
    rw [dif_pos hi]
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ ha0]

end G
end PadicSections
