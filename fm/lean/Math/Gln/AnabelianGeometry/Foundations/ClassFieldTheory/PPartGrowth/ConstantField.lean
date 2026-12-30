import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.Existence
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.Separability
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.SeparableFixedElement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open IntermediateField

theorem constExtIsFunctionField_holds : ConstExtIsFunctionField := by
  intro p hp ka K _ _ _ _ _ hK f K1 hCE _ hnpo
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨K1', hCE', -, hsep', ka1, i1, i2, i3, i4, hff, hcard⟩ :=
    existsSepConstantExtension_holds p hp ka K hK f hCE.1
  have hfix : K1.fixingSubgroup = K1'.fixingSubgroup := by
    ext g
    rw [hCE.2 g, hCE'.2 g]
  have heq : K1 = K1' := by
    apply le_antisymm
    · intro x hx
      apply mem_of_isSeparable_of_fixingSubgroup_fixed K1' x
      · exact (constantExtensionSubfield_forall_isSeparable p K x (hnpo x hx)).tower_top K1'
      · intro g hg
        rw [← hfix] at hg
        exact (mem_fixingSubgroup_iff _ _).1 hg x hx
    · intro x hx
      apply mem_of_isSeparable_of_fixingSubgroup_fixed K1 x
      · have h1 := Algebra.IsSeparable.isSeparable K (⟨x, hx⟩ : K1')
        have h2 : IsSeparable K x := by
          unfold IsSeparable at h1 ⊢
          rw [← minpoly.algebraMap_eq (algebraMap K1' (HE.Cl K)).injective] at h1
          exact h1
        exact h2.tower_top K1
      · intro g hg
        rw [hfix] at hg
        exact (mem_fixingSubgroup_iff _ _).1 hg x hx
  subst heq
  exact ⟨ka1, i1, i2, i3, i4, hff, hcard⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
