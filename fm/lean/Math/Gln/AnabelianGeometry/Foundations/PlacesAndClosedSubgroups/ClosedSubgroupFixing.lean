import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldFixing

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace SeparableFixingClosedSubgroup

open IntermediateField Pointwise

variable {K : Type} [Field K]

theorem fixingSubgroup_normal_of_normal (E : IntermediateField K (HE.Cl K)) (hE : Normal K E) :
    (E.fixingSubgroup : Subgroup (HE.GK K)).Normal := by
  refine ⟨fun τ hτ σ => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
  intro x hx
  have hmap := (normal_iff_forall_map_le'.1 hE) σ⁻¹
  have hx' : (σ⁻¹ : HE.GK K) x ∈ E := hmap ⟨x, hx, rfl⟩
  have h1 := hτ _ hx'
  change σ (τ (σ⁻¹ x)) = x
  rw [h1]
  exact σ.apply_symm_apply x

theorem mem_of_isClosed (H : Subgroup (HE.GK K)) (hC : IsClosed (H : Set (HE.GK K))) (σ : HE.GK K)
    (hσ : ∀ x ∈ (fixedField H ⊓ separableClosure K (HE.Cl K) : IntermediateField K (HE.Cl K)), σ x = x) :
    σ ∈ H := by
  by_contra hn
  have hop : IsOpen {τ : HE.GK K | σ * τ ∉ H} :=
    hC.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1 : {τ : HE.GK K | σ * τ ∉ H} ∈ nhds (1 : HE.GK K) :=
    hop.mem_nhds (by simpa using hn)
  obtain ⟨E0, hfd, hnorm, hE0⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (HE.Cl K) _).1 h1
  have := fixingSubgroup_normal_of_normal E0 hnorm
  set W : Subgroup (HE.GK K) := H ⊔ E0.fixingSubgroup with hW
  have hWo : IsOpen (W : Set (HE.GK K)) :=
    Subgroup.isOpen_mono le_sup_right E0.fixingSubgroup_isOpen
  have hσW : σ ∈ W := by
    refine mem_of_fixes_separableFixedField W hWo σ fun x hx => hσ x ?_
    rw [mem_sepFix] at hx
    rw [IntermediateField.mem_inf, mem_fixedField_iff, mem_separableClosure_iff]
    exact ⟨fun h hh => hx.1 h (le_sup_left (b := E0.fixingSubgroup) hh), hx.2⟩
  have hσW' : σ ∈ ((H : Set (HE.GK K)) * (E0.fixingSubgroup : Set (HE.GK K))) := by
    rw [← Subgroup.mul_normal]
    exact hσW
  obtain ⟨h, hh, u, hu, rfl⟩ := hσW'
  have hu' : u⁻¹ ∈ (E0.fixingSubgroup : Set (HE.GK K)) := E0.fixingSubgroup.inv_mem hu
  have := hE0 hu'
  simp only [Set.mem_ofPred_eq, mul_inv_cancel_right] at this
  exact this hh

end SeparableFixingClosedSubgroup
end HR
end G
end PadicSections

end
