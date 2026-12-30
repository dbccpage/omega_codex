import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem isSplittingField_X_pow_sub_X_of_card (M : Type) [Field M] (p : ℕ) [CharP M p]
    (L : Subfield M) (q : ℕ) (hq : p ∣ q) (hq1 : 1 < q)
    (hgen : ∀ x : M, x ∈ Subfield.closure ((L : Set M) ∪ {c | c ^ q = c}))
    (hcard : Nat.card {c : M // c ^ q = c} = q) :
    IsSplittingField L M (X ^ q - X : L[X]) := by
  classical
  have hmap : (X ^ q - X : L[X]).map (algebraMap L M) = X ^ q - X := by
    simp [Polynomial.map_sub, Polynomial.map_pow]
  have hsepM : (X ^ q - X : M[X]).Separable := galois_poly_separable p q hq
  have hne : (X ^ q - X : M[X]) ≠ 0 := hsepM.ne_zero
  have hdeg : (X ^ q - X : M[X]).natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq M hq1
  have hmem : ∀ c : M, c ∈ (X ^ q - X : M[X]).roots ↔ c ^ q = c := by
    intro c
    rw [mem_roots hne]
    simp [sub_eq_zero]
  refine ⟨?_, ?_⟩
  · rw [hmap, splits_iff_card_roots, hdeg]
    rw [← Multiset.toFinset_card_of_nodup (nodup_roots hsepM)]
    calc (X ^ q - X : M[X]).roots.toFinset.card = Nat.card {c : M // c ^ q = c} := by
          rw [← Nat.card_eq_finsetCard]
          exact Nat.card_congr (Equiv.subtypeEquivRight (fun c => by rw [Multiset.mem_toFinset, hmem]))
      _ = q := hcard
  · have hrs : ∀ c : M, c ∈ (X ^ q - X : L[X]).rootSet M ↔ c ^ q = c := by
      intro c
      rw [mem_rootSet']
      simp [hmap, hne, sub_eq_zero, aeval_def, eval₂_eq_eval_map]
    have halg : ∀ x ∈ (X ^ q - X : L[X]).rootSet M, IsAlgebraic L x := by
      intro x hx
      exact ⟨_, (mem_rootSet'.1 hx).1 |> fun h => by
        intro h0; exact h (by rw [h0, Polynomial.map_zero]), (mem_rootSet'.1 hx).2⟩
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    rw [eq_top_iff]
    intro x _
    have hle : Subfield.closure ((L : Set M) ∪ {c | c ^ q = c}) ≤
        (IntermediateField.adjoin L ((X ^ q - X : L[X]).rootSet M : Set M)).toSubfield := by
      rw [Subfield.closure_le]
      rintro y (hy | hy)
      · exact (IntermediateField.adjoin L _).algebraMap_mem ⟨y, hy⟩
      · exact IntermediateField.subset_adjoin L _ ((hrs y).2 hy)
    exact hle (hgen x)

end KummerReductionSourceData
end G
end PadicSections
