import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.AlgebraicOverRationalField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.NormDegree

noncomputable section

namespace PadicSections
namespace G

open HE

theorem finiteOverTranscendental_holds : FiniteOverTranscendental := by
  classical
  intro p _ ka K _ _ _ _ _ _ hF E hfin s0 hs0 hk
  refine ⟨transcendental_of_not_mem_kSet p hk, ?_⟩
  set kb := ClosureConstantsSubfield (K := K) p
  set F := IntermediateField.adjoin kb {s0}
  obtain ⟨t, ht⟩ := hF.1
  obtain ⟨u, hu⟩ := IntermediateField.fg_of_fg_toSubalgebra E
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1
      (show Module.Finite K (Subalgebra.toSubmodule E.toSubalgebra) from hfin)))
  set G : Set (Cl K) := (algebraMap K (Cl K)) '' (t : Set K) ∪ (u : Set (Cl K))
  have hFiniteAdelicSubgroup : G.Finite := ((t.finite_toSet).image _).union u.finite_toSet
  have : Finite G := hFiniteAdelicSubgroup.to_subtype
  have hFG : FiniteDimensional F (IntermediateField.adjoin F G) :=
    IntermediateField.finiteDimensional_adjoin fun z _ =>
      (isAlgebraic_closure_over_adjoin_nonConstant p ka K hF s0 hk z).isIntegral
  have hkbF : ∀ y ∈ kSet (K := K) p, y ∈ IntermediateField.adjoin F G := by
    intro y hy
    have h1 : y ∈ F := IntermediateField.algebraMap_mem F (⟨y, hy⟩ : kb)
    exact IntermediateField.algebraMap_mem _ (⟨y, h1⟩ : F)
  have hK : ∀ k : K, algebraMap K (Cl K) k ∈ IntermediateField.adjoin F G := by
    intro k
    have hk' : k ∈ IntermediateField.adjoin ka (t : Set K) := by rw [ht]; trivial
    induction hk' using IntermediateField.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin F G (Or.inl ⟨y, hy, rfl⟩)
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply]
      exact hkbF _ (algebraMap_mem_kSet p ka K c)
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact inv_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  have hE : ∀ e ∈ E, e ∈ IntermediateField.adjoin F G := by
    intro e he
    rw [← hu] at he
    induction he using IntermediateField.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin F G (Or.inr hy)
    | algebraMap c => exact hK c
    | add a b _ _ ha hb => exact add_mem ha hb
    | inv a _ ha => exact inv_mem ha
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have hle : IntermediateField.adjoin F (CompositumWithConstants p E : Set (Cl K)) ≤
      IntermediateField.adjoin F G := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    have hcl : CompositumWithConstants p E ≤ (IntermediateField.adjoin F G).toSubfield := by
      refine Subfield.closure_le.2 ?_
      rintro z (hz | hz)
      · exact hE z hz
      · exact hkbF z hz
    exact hcl hy
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

end G
end PadicSections

end
