import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements

namespace PadicSections
namespace G
namespace V

open PadicSections.V

theorem fieldMapAsAlgebra_holds : Z.FieldMapAsAlgebra := by
  intro K L _ _ ι z N hN hadj hrk
  let _ : Algebra K L := ι.toAlgebra
  have : Module.Finite ι.fieldRange L := Module.finite_of_finrank_pos (hrk ▸ hN)
  have halg : IsAlgebraic ι.fieldRange z := IsAlgebraic.of_finite _ z
  have hsub : Algebra.adjoin ι.fieldRange {z} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg, hadj]
    rfl
  have hrange : Set.range (algebraMap K L) = Set.range (algebraMap ι.fieldRange L) := by
    change Set.range ι = Set.range (Subtype.val : ι.fieldRange → L)
    rw [Subtype.range_coe, RingHom.coe_fieldRange]
  refine ⟨?_, ?_⟩
  · apply Subalgebra.toSubring_injective
    rw [Algebra.adjoin_eq_ring_closure, hrange, ← Algebra.adjoin_eq_ring_closure, hsub]
    rfl
  · rw [← hrk]
    exact Algebra.finrank_eq_of_equiv_equiv ι.rangeRestrictFieldEquiv (RingEquiv.refl L)
      (by ext x; rfl)

end V
end G
end PadicSections
