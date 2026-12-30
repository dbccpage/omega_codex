import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.UniquePole

noncomputable section

namespace PadicSections
namespace V

theorem mem_span_weight_le_iff_tableMaxSupportWeight_le {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}
    (d : Fin (m + 1) → ℕ) {x : F} {om : Fin (m + 1) → F} (k : ℕ) (f : F) :
    f ∈ Submodule.span K (TableMonomial x om '' ↑((Finset.range (k + 1) ×ˢ
      (Finset.univ : Finset (Fin (m + 1)))).filter (fun a => (m + 1) * a.1 + d a.2 ≤ k))) ↔
    ∃ l : ℕ × Fin (m + 1) →₀ K, TableMaxSupportWeight d l ≤ k ∧
      f = Finsupp.linearCombination K (TableMonomial x om) l := by
  rw [Finsupp.mem_span_image_iff_linearCombination]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, ?_, rfl⟩
    refine Finset.sup_le fun a ha => ?_
    have := (Finset.mem_filter.mp (hl ha)).2
    exact this
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, fun a ha => ?_, rfl⟩
    have hw : TableMonomialWeight d a ≤ k := le_trans (Finset.le_sup (f := TableMonomialWeight d) ha) hl
    simp only [TableMonomialWeight] at hw
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true,
      Set.mem_ofPred_eq]
    refine ⟨?_, hw⟩
    nlinarith

theorem span_finrank {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}
    (d : Fin (m + 1) → ℕ) {x : F} {om : Fin (m + 1) → F}
    (hi : LinearIndependent K (TableMonomial x om)) (k : ℕ) :
    Module.finrank K (Submodule.span K (TableMonomial x om '' ↑((Finset.range (k + 1) ×ˢ
      (Finset.univ : Finset (Fin (m + 1)))).filter (fun a => (m + 1) * a.1 + d a.2 ≤ k)))) =
    ((Finset.range (k + 1) ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
      (fun a => (m + 1) * a.1 + d a.2 ≤ k)).card := by
  set s := (Finset.range (k + 1) ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
    (fun a => (m + 1) * a.1 + d a.2 ≤ k)
  rw [Set.image_eq_range]
  have h := finrank_span_eq_card (hi.comp _ (Subtype.val_injective (p := fun a => a ∈ (s : Set (ℕ × Fin (m + 1))))))
  rw [Function.comp_def] at h
  rw [h]
  exact Fintype.card_coe s

end V
end PadicSections
