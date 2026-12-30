import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G

open HE

theorem pow_sub_mem_fixingSubgroup_key {K : Type} [Field K] (E : IntermediateField K (Cl K)) (g : GK K) (a b : ℕ)
    (hab : a < b) (h : ∀ x : E, (g ^ a) (x : Cl K) = (g ^ b) (x : Cl K)) :
    g ^ (b - a) ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h1 := h ⟨x, hx⟩
  have h3 : g ^ b = g ^ a * g ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le]
  rw [h3, AlgEquiv.mul_apply] at h1
  exact ((g ^ a).injective h1).symm

theorem exists_pow_mem_of_isOpen_subgroup {K : Type} [Field K] (U' : Subgroup (GK K)) (hU : IsOpen (U' : Set (GK K)))
    (g : GK K) : ∃ N : ℕ, 1 ≤ N ∧ g ^ N ∈ U' := by
  obtain ⟨E, hfin, hE⟩ :=
    (krullTopology_mem_nhds_one_iff K (Cl K) _).1 (hU.mem_nhds U'.one_mem)
  let f : ℕ → (E →ₐ[K] Cl K) := fun n => ((g ^ n : GK K) : Cl K →ₐ[K] Cl K).comp E.val
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hx : ∀ x : E, (g ^ i) (x : Cl K) = (g ^ j) (x : Cl K) := fun x => by
    have := congrArg (fun φ : E →ₐ[K] Cl K => φ x) he
    simpa [f] using this
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨j - i, by omega, hE (pow_sub_mem_fixingSubgroup_key E g i j h hx)⟩
  · exact ⟨i - j, by omega, hE (pow_sub_mem_fixingSubgroup_key E g j i h fun x => (hx x).symm)⟩

end G
end PadicSections
