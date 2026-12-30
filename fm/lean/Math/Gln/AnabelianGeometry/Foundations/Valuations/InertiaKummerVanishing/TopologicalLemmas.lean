import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem galois_apply_locally_constant (g : GK K) (a : Cl K) :
    ∃ U : Set (GK K), IsOpen U ∧ g ∈ U ∧ ∀ h ∈ U, h a = g a := by
  have hfd : FiniteDimensional K (IntermediateField.adjoin K ({a} : Set (Cl K))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  set H := (IntermediateField.adjoin K ({a} : Set (Cl K))).fixingSubgroup
  have hH : IsOpen (H : Set (GK K)) := IntermediateField.fixingSubgroup_isOpen _
  refine ⟨(fun x => g * x) '' (H : Set (GK K)), isOpenMap_mul_left g _ hH, ⟨1, H.one_mem, mul_one g⟩, ?_⟩
  rintro h ⟨x, hx, rfl⟩
  have hxa : x a = a := (IntermediateField.mem_fixingSubgroup_iff _ x).1 hx a
    (IntermediateField.subset_adjoin K _ (Set.mem_singleton a))
  show (g * x) a = g a
  rw [AlgEquiv.mul_apply, hxa]

theorem isClosed_setOf_forall_galois_apply (φ : Cl K → Cl K → Prop) : IsClosed {g : GK K | ∀ a, φ a (g a)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hg
  obtain ⟨a, ha⟩ := hg
  obtain ⟨U, hU, hgU, hUa⟩ := galois_apply_locally_constant g a
  refine ⟨U, ?_, hU, hgU⟩
  intro h hh hh'
  exact ha (hUa h hh ▸ hh' a)

end G
end PadicSections

end
