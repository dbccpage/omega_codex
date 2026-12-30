import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.IntermediateFields

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F] (k' : IntermediateField k κ)

attribute [local instance] constantCompositumAlgebraConstants constantCompositumAlgebraBase constantCompositumAlgebraTop

theorem coe_algebraMap_constantCompositum (f : L) : ((algebraMap L (constantCompositumSubfield (L := L) (F := F) k') f : constantCompositumSubfield (L := L) (F := F) k') : F) =
    algebraMap L F f := rfl

theorem constantCompositum_coe_algebraMap_constants (a : k') : ((algebraMap k' (constantCompositumSubfield (L := L) (F := F) k') a : constantCompositumSubfield (L := L) (F := F) k') : F) =
    algebraMap κ F (a : κ) := rfl

theorem constantCompositum_algF (z : constantCompositumSubfield (L := L) (F := F) k') : algebraMap (constantCompositumSubfield (L := L) (F := F) k') F z = (z : F) := rfl

theorem constantCompositum_closure_eq_top_ambient (hF : IsConstantCompositum k L κ F) :
    Subfield.closure (Set.range (algebraMap (constantCompositumSubfield (L := L) (F := F) k') F) ∪ Set.range (algebraMap κ F)) = ⊤ := by
  rw [eq_top_iff, ← hF.2.2.2]
  apply Subfield.closure_mono
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · exact Or.inl ⟨algebraMap L (constantCompositumSubfield (L := L) (F := F) k') f, rfl⟩
  · exact Or.inr ⟨a, rfl⟩

theorem constantCompositum_compat_intermediate : ∀ a : k', algebraMap (constantCompositumSubfield (L := L) (F := F) k') F (algebraMap k' (constantCompositumSubfield (L := L) (F := F) k') a) =
    algebraMap κ F (algebraMap k' κ a) := fun _ => rfl

theorem constantCompositum_compat_base (hF : IsConstantCompositum k L κ F) : ∀ a : k, algebraMap L (constantCompositumSubfield (L := L) (F := F) k') (algebraMap k L a) =
    algebraMap k' (constantCompositumSubfield (L := L) (F := F) k') (algebraMap k k' a) := by
  intro a
  apply Subtype.ext
  rw [coe_algebraMap_constantCompositum, constantCompositum_coe_algebraMap_constants, hF.2.2.1]
  rfl

theorem constantCompositum_closure_eq_top_self :
    Subfield.closure (Set.range (algebraMap L (constantCompositumSubfield (L := L) (F := F) k')) ∪
      Set.range (algebraMap k' (constantCompositumSubfield (L := L) (F := F) k'))) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  set S := Subfield.closure (Set.range (algebraMap L (constantCompositumSubfield (L := L) (F := F) k')) ∪
      Set.range (algebraMap k' (constantCompositumSubfield (L := L) (F := F) k')))
  have hle : constantCompositumSubfield (L := L) (F := F) k' ≤ S.map (constantCompositumSubfield (L := L) (F := F) k').subtype := by
    unfold constantCompositumSubfield
    rw [Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨algebraMap L (constantCompositumSubfield (L := L) (F := F) k') f, Subfield.subset_closure (Or.inl ⟨f, rfl⟩), rfl⟩
    · exact ⟨algebraMap k' (constantCompositumSubfield (L := L) (F := F) k') ⟨a, ha⟩, Subfield.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩), rfl⟩
  obtain ⟨w, hw, hwz⟩ := hle z.2
  have : w = z := Subtype.ext hwz
  exact this ▸ hw

theorem constantCompositum_isBaseChange (hF : IsConstantCompositum k L κ F) (hL' : B.IsFunField k' (constantCompositumSubfield (L := L) (F := F) k')) :
    IsConstantCompositum k L k' (constantCompositumSubfield (L := L) (F := F) k') ∧ IsConstantCompositum k' (constantCompositumSubfield (L := L) (F := F) k') κ F :=
  ⟨⟨hF.1, hL', constantCompositum_compat_base k' hF, constantCompositum_closure_eq_top_self k'⟩, ⟨hL', hF.2.1, constantCompositum_compat_intermediate k', constantCompositum_closure_eq_top_ambient k' hF⟩⟩

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
