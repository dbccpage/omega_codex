import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Degree

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

theorem span_range_constants_eq_top {ka K ka' K' : Type} [Field ka] [Finite ka'] [Field K] [Algebra ka K] [Field ka']
    [Field K'] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K']
    (hcl : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) = ⊤) :
    Submodule.span K (Set.range (algebraMap ka' K')) = ⊤ := by
  have hint : ∀ x ∈ Set.range (algebraMap ka' K'), IsIntegral K x := by
    rintro _ ⟨a, rfl⟩
    haveI := Fintype.ofFinite ka'
    refine ⟨Polynomial.X ^ Fintype.card ka' - Polynomial.X, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub
      rw [Polynomial.degree_X]
      exact_mod_cast (Fintype.one_lt_card (α := ka'))
    · simp [Polynomial.eval₂_sub, ← map_pow, FiniteField.pow_card]
  have hadj : IntermediateField.adjoin K (Set.range (algebraMap ka' K')) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) ≤
        (IntermediateField.adjoin K (Set.range (algebraMap ka' K'))).toSubfield := by
      rw [Subfield.closure_le]
      rintro w (⟨c, rfl⟩ | hw)
      · exact (IntermediateField.adjoin K _).algebraMap_mem c
      · exact IntermediateField.subset_adjoin K _ hw
    rw [hcl] at hle
    exact hle (Subfield.mem_top z)
  have halg : Algebra.adjoin K (Set.range (algebraMap ka' K')) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x hx => (hint x hx).isAlgebraic), hadj]
    rfl
  have hmon : (Submonoid.closure (Set.range (algebraMap ka' K')) : Set K') = Set.range (algebraMap ka' K') := by
    let M0 : Submonoid K' := { carrier := Set.range (algebraMap ka' K')
                               mul_mem' := by
                                 rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
                                 exact ⟨a * b, map_mul _ _ _⟩
                               one_mem' := ⟨1, map_one _⟩ }
    have := Submonoid.closure_eq M0
    exact congrArg (fun S : Submonoid K' => (S : Set K')) this
  rw [eq_top_iff]
  intro z _
  have hz : z ∈ Subalgebra.toSubmodule (Algebra.adjoin K (Set.range (algebraMap ka' K'))) := by
    rw [halg]; trivial
  rw [Algebra.adjoin_eq_span, hmon] at hz
  exact hz

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
