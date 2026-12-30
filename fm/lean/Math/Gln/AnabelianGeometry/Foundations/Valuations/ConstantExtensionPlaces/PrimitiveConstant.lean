import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G

theorem exists_constant_mem_adjoin_simple {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    {x : AlgebraicClosure K} (hx : x ∈ ConstantFieldCompositum₃ ka K) :
    ∃ b : AlgebraicClosure K, b ∈ closureConstantSubfield ka K ∧ x ∈ IntermediateField.adjoin K {b} := by
  classical
  obtain ⟨T, hT, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
  set E := IntermediateField.adjoin ka (T : Set (AlgebraicClosure K))
  have hTi : ∀ t ∈ (T : Set (AlgebraicClosure K)), IsIntegral ka t :=
    fun t ht => ConstantsAlgebraicClosure.int_of_mem_const (hT ht)
  haveI : FiniteDimensional ka E := IntermediateField.finiteDimensional_adjoin hTi
  haveI : Finite E := Module.finite_of_finite ka
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top ka E
  set b : AlgebraicClosure K := (α : AlgebraicClosure K)
  have hbE : IsIntegral ka b := by
    have := (Algebra.IsIntegral.isIntegral (R := ka) α)
    exact this.map E.val
  refine ⟨b, Subfield.subset_closure (ConstantsAlgebraicClosure.mem_const_of_int hbE), ?_⟩
  have hle : IntermediateField.adjoin K (T : Set (AlgebraicClosure K)) ≤
      IntermediateField.adjoin K {b} := by
    rw [IntermediateField.adjoin_le_iff]
    intro t ht
    have htE : (⟨t, IntermediateField.subset_adjoin ka _ ht⟩ : E) ∈ IntermediateField.adjoin ka {α} := by
      rw [hα]; trivial
    have h2 : t ∈ IntermediateField.map E.val (IntermediateField.adjoin ka {α}) :=
      ⟨_, htE, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h3 : IntermediateField.adjoin ka {E.val α} ≤
        (IntermediateField.adjoin K {b}).restrictScalars ka := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.mem_adjoin_simple_self K b
    exact h3 h2
  exact hle hxT

end G
end PadicSections

end
