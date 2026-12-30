import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.SubfieldCompositum

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₂ {K M : Type} [Field K] [IsAlgClosed K] [Field M] [Algebra K M] (a : M)
    (h : IsAlgebraic K a) : a ∈ Set.range (algebraMap K M) := by
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a}) :=
    IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin K {a})
  have ha : a ∈ IntermediateField.adjoin K {a} := IntermediateField.mem_adjoin_simple_self K a
  rw [hb] at ha
  exact IntermediateField.mem_bot.mp ha

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F] (k' : IntermediateField k κ)

attribute [local instance] constantCompositumAlgebraConstants constantCompositumAlgebraBase constantCompositumAlgebraTop

theorem constantCompositum_constants_algebraically_closed [IsAlgClosed k'] : ∀ a : constantCompositumSubfield (L := L) (F := F) k', IsAlgebraic k' a →
    a ∈ Set.range (algebraMap k' (constantCompositumSubfield (L := L) (F := F) k')) := fun a h => mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₂ a h

theorem fg_top_constantCompositum (hF : IsConstantCompositum k L κ F) : (⊤ : IntermediateField k' (constantCompositumSubfield (L := L) (F := F) k')).FG := by
  obtain ⟨S, hS⟩ := hF.1.1
  refine ⟨S.image (algebraMap L (constantCompositumSubfield (L := L) (F := F) k')), ?_⟩
  set A := IntermediateField.adjoin k' (↑(S.image (algebraMap L (constantCompositumSubfield (L := L) (F := F) k'))) :
    Set (constantCompositumSubfield (L := L) (F := F) k'))
  have hle : (IntermediateField.adjoin k (S : Set L)).toSubfield ≤
      Subfield.comap (algebraMap L (constantCompositumSubfield (L := L) (F := F) k')) A.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | hs)
    · show algebraMap L (constantCompositumSubfield (L := L) (F := F) k') (algebraMap k L a) ∈ A
      rw [constantCompositum_compat_base k' hF]
      exact A.algebraMap_mem _
    · exact IntermediateField.subset_adjoin k' _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
  have hrange : ∀ f : L, algebraMap L (constantCompositumSubfield (L := L) (F := F) k') f ∈ A := by
    intro f
    rw [hS] at hle
    exact hle (show f ∈ (⊤ : IntermediateField k L) from IntermediateField.mem_top)
  rw [eq_top_iff]
  intro z _
  have htop : (⊤ : Subfield (constantCompositumSubfield (L := L) (F := F) k')) ≤ A.toSubfield := by
    rw [← constantCompositum_closure_eq_top_self k', Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact hrange f
    · exact A.algebraMap_mem a
  exact htop (Subfield.mem_top z)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
