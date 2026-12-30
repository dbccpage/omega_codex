import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.Towers

namespace PadicSections
namespace G

theorem isOpen_stabilizer_gal {ka K : Type} [Finite ka] [Field K] {l : ℕ} (r : M ka K l) :
    IsOpen (MulAction.stabilizer (Gal ka K l) r : Set (Gal ka K l)) := by
  have hint : IsIntegral K r := Algebra.IsIntegral.isIntegral r
  have := IntermediateField.adjoin.finiteDimensional hint
  refine Subgroup.isOpen_mono ?_ (IntermediateField.adjoin K {r}).fixingSubgroup_isOpen
  intro g hg
  exact hg ⟨r, IntermediateField.mem_adjoin_simple_self K r⟩

theorem stabilizerOpen_holds : StabilizerOpen := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al _ H hH
  refine ⟨fun r => ?_, ?_⟩
  · show IsOpen ((H ⊓ MulAction.stabilizer (Gal ka₂ K₂ l) r : Subgroup _) : Set (Gal ka₂ K₂ l))
    rw [Subgroup.coe_inf]
    exact IsOpen.inter hH (isOpen_stabilizer_gal r)
  · show H ⊓ MulAction.stabilizer (Gal ka₂ K₂ l) (1 : M ka₂ K₂ l) = H
    refine inf_eq_left.2 (fun g _ => ?_)
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, map_one]

end G
end PadicSections
