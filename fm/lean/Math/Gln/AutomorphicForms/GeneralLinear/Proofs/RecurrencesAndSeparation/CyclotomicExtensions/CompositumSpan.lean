import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

namespace GeneralLinearForms.Proofs₂.CyclotomicCompositumSpan

open GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ProductsFromTransfers

theorem span_top (T : Set ℕ) (k L L' : Type) [Field k] [Field L] [Field L'] [Algebra k L] [Algebra L L'] [Algebra k L']
    [IsScalarTower k L L'] (h : IsCyclotomicExtension T L L') :
    Submodule.span (IntermediateField.adjoin k {b : L' | ∃ n ∈ T, n ≠ 0 ∧ b ^ n = 1})
      (Set.range (algebraMap L L')) = ⊤ := by
  set E := IntermediateField.adjoin k {b : L' | ∃ n ∈ T, n ≠ 0 ∧ b ^ n = 1} with hE
  have h1 : Subalgebra.toSubmodule (Algebra.adjoin E (Set.range (algebraMap L L')))
      = Submodule.span E (Set.range (algebraMap L L')) := by
    rw [Algebra.adjoin_eq_span]
    congr 1
    have : (Set.range (algebraMap L L')) = (MonoidHom.mrange (algebraMap L L' : L →* L') : Set L') := by
      ext x; simp
    rw [this, Submonoid.closure_eq]
  rw [← h1, Algebra.toSubmodule_eq_top, Algebra.eq_top_iff]
  intro x
  have hx := h.adjoin_roots x
  induction hx using Algebra.adjoin_induction with
  | mem r hr =>
    exact (Algebra.adjoin E (Set.range (algebraMap L L'))).algebraMap_mem
      (⟨r, IntermediateField.subset_adjoin k _ hr⟩ : E)
  | algebraMap l => exact Algebra.subset_adjoin ⟨l, rfl⟩
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

theorem main : St_sq1 := by
  intro T k L L' _ _ _ _ _ _ _ _ _ _ h
  refine ⟨IntermediateField.adjoin k {b : L' | ∃ n ∈ T, n ≠ 0 ∧ b ^ n = 1}, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨inferInstance, inferInstance, ?_, h⟩, span_top T k L L' h⟩
  exact IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot _ _ _
    (fun n hn h0 => h.exists_isPrimitiveRoot hn h0)

end GeneralLinearForms.Proofs₂.CyclotomicCompositumSpan
