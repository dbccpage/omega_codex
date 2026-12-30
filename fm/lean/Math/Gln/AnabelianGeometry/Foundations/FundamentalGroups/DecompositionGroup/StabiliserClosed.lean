import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PlaceStabilizerClosed

variable {K0 M : Type} [Field K0] [Field M] [Algebra K0 M] [Algebra.IsAlgebraic K0 M]

theorem isOpen_eq (σ : M ≃ₐ[K0] M) (x : M) : IsOpen {τ : M ≃ₐ[K0] M | τ x = σ x} := by
  have hx : IsIntegral K0 x := Algebra.IsIntegral.isIntegral x
  haveI := IntermediateField.adjoin.finiteDimensional hx
  have ho := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin K0 {x})
  rw [isOpen_iff_forall_mem_open]
  intro τ hτ
  have hc : Continuous (fun ρ : M ≃ₐ[K0] M => τ⁻¹ * ρ) := continuous_const.mul continuous_id
  refine ⟨(fun ρ => τ⁻¹ * ρ) ⁻¹' ((IntermediateField.adjoin K0 {x}).fixingSubgroup : Set _), ?_,
    ho.preimage hc, ?_⟩
  · intro ρ hρ
    simp only [Set.mem_preimage, SetLike.mem_coe] at hρ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hρ
    have h1 := hρ x (IntermediateField.mem_adjoin_simple_self K0 x)
    rw [AlgEquiv.mul_apply] at h1
    have h2 : ρ x = τ x := by
      have := congrArg τ h1
      rwa [show τ (τ⁻¹ (ρ x)) = ρ x from AlgEquiv.apply_symm_apply τ (ρ x)] at this
    show ρ x = σ x
    rw [h2]; exact hτ
  · simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]
    exact Subgroup.one_mem _

theorem isClosed_keep (w : ValuationSubring M) :
    IsClosed {σ : M ≃ₐ[K0] M | ∀ x : M, σ x ∈ w ↔ x ∈ w} := by
  have : {σ : M ≃ₐ[K0] M | ∀ x : M, σ x ∈ w ↔ x ∈ w} =
      ⋂ x : M, {σ : M ≃ₐ[K0] M | σ x ∈ w ↔ x ∈ w} := by
    ext σ; simp
  rw [this]
  refine isClosed_iInter fun x => ?_
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨{τ | τ x = σ x}, ?_, isOpen_eq σ x, rfl⟩
  intro τ hτ
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hσ ⊢
  rw [show τ x = σ x from hτ]; exact hσ

end PlaceStabilizerClosed


end G
end PadicSections
