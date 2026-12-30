import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

theorem exists_ringHom_extending_algebraMap (L A F AA : Type) [Field L] [Field A] [Algebra L A] [Field F]
    [Algebra L F] [Field AA] [Algebra F AA] [IsAlgClosed AA] [Algebra.IsAlgebraic L A]
    (E : IntermediateField L A) :
    ∃ ι : E →+* AA, ∀ a : L, ι (algebraMap L E a) = algebraMap F AA (algebraMap L F a) := by
  letI : Algebra L AA := ((algebraMap F AA).comp (algebraMap L F)).toAlgebra
  haveI : Algebra.IsAlgebraic L E :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.2 (Algebra.IsAlgebraic.isAlgebraic (x : A))⟩
  let f : E →ₐ[L] AA := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun a => f.commutes a⟩

end G
end PadicSections
