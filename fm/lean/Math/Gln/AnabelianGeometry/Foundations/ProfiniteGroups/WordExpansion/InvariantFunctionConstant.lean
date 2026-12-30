import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

theorem eq_apply_one_of_generator_invariant {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {d : ℕ}
    (x : Fin d → F) (hden : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F))
    {M : Type} [TopologicalSpace M] [T2Space M] (ps : F → M) (hc : Continuous ps)
    (h : ∀ i g, ps (x i * g) = ps g) : ∀ g, ps g = ps 1 := by
  let H : Subgroup F :=
    { carrier := {y | ∀ g, ps (y * g) = ps g}
      one_mem' := by intro g; simp
      mul_mem' := by
        intro a b ha hb g
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [mul_assoc, ha, hb]
      inv_mem' := by
        intro a ha g
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [← ha (a⁻¹ * g), ← mul_assoc, mul_inv_cancel, one_mul] }
  have hle : Subgroup.closure (Set.range x) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hcl : IsClosed (H : Set F) := by
    have : (H : Set F) = ⋂ g : F, {y | ps (y * g) = ps g} := by
      ext y; simp [H]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (hc.comp (continuous_mul_const g)) continuous_const
  intro g
  have hg : g ∈ (H : Set F) := by
    have h1 : closure ((Subgroup.closure (Set.range x) : Subgroup F) : Set F) ⊆ H :=
      closure_minimal hle hcl
    rw [hden.closure_eq] at h1
    exact h1 (Set.mem_univ g)
  have := hg 1
  simpa using this

end HasNonzeroRiemannRochSpace
end G
end PadicSections
