import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.GeometricSubgroup
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusExistence

noncomputable section

namespace PadicSections
namespace G

open GeometricTowerFields

theorem existsFrobeniusLift_holds : ExistsFrobeniusLift := by
  intro p hp ka K _ _ _ _ _ hK
  obtain ⟨σ, hσ⟩ := FrobeniusTowerRestriction.exists_frobenius_holds p ka K hp hK
  exact ⟨σ, fun c => hσ c c.2⟩

theorem openSubgroupHasFiniteIndex_holds : OpenSubgroupHasFiniteIndex := by
  intro K _ H hH
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) H).1
    (hH.mem_nhds H.one_mem)
  let F : Subgroup (HE.GK K) := E.fixingSubgroup
  have hFH : F ≤ H := fun g hg => hsub hg
  let φ : HE.GK K → (E →ₐ[K] HE.Cl K) := fun g => (g : HE.Cl K →ₐ[K] HE.Cl K).comp E.val
  have hφ : ∀ a b : HE.GK K, φ a = φ b ↔ a⁻¹ * b ∈ F := by
    intro a b
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have := congrArg (fun f : E →ₐ[K] HE.Cl K => f ⟨x, hx⟩) h
      simp only [φ, AlgHom.comp_apply, IntermediateField.val_mk, AlgEquiv.coe_toAlgHom] at this
      rw [AlgEquiv.mul_apply, ← this, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    · intro h
      ext ⟨x, hx⟩
      have := h x hx
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
      simp only [φ, AlgHom.comp_apply, IntermediateField.val_mk, AlgEquiv.coe_toAlgHom]
      calc a x = a (a.symm (b x)) := by rw [this]
        _ = b x := a.apply_symm_apply _
  let ψ : HE.GK K ⧸ F → (E →ₐ[K] HE.Cl K) := Quotient.lift φ (fun a b h => by
    exact (hφ a b).2 (QuotientGroup.leftRel_apply.1 h))
  have hinj : Function.Injective ψ := by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    intro h
    exact Quotient.sound ((QuotientGroup.leftRel_apply).2 ((hφ _ _).1 h))
  have : Finite (HE.GK K ⧸ F) := Finite.of_injective ψ hinj
  have : F.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_of_le hFH

end G
end PadicSections
