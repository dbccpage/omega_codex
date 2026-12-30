import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open HE

theorem exists_pow_mem_fixingSubgroup {K : Type} [Field K] (E : IntermediateField K (Cl K))
    [FiniteDimensional K E] (s : GK K) :
    ∃ m : ℕ, 1 ≤ m ∧ s ^ m ∈ E.fixingSubgroup := by
  let f : ℕ → (E →ₐ[K] Cl K) := fun i => ((s ^ i : GK K) : Cl K →ₐ[K] Cl K).comp E.val
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ a b : ℕ, f a = f (a + b) → s ^ b ∈ E.fixingSubgroup := by
    intro a b h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 := congrArg (fun φ : E →ₐ[K] Cl K => φ ⟨x, hx⟩) h
    simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at h1
    rw [pow_add, AlgEquiv.mul_apply] at h1
    exact ((s ^ a).injective h1).symm
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, key i (j - i) ?_⟩
    rw [Nat.add_sub_cancel' h.le]; exact hf
  · refine ⟨i - j, by omega, key j (i - j) ?_⟩
    rw [Nat.add_sub_cancel' h.le]; exact hf.symm

end G
end PadicSections

end
