import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.FixedElements

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem exists_extension_mem_fixingSubgroup {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] (T E : IntermediateField L A) [Normal L T] [Normal L E]
    [FiniteDimensional L E] (g : T ≃ₐ[L] T) (hg : ∀ t : T, (t : A) ∈ E → g t = t) :
    ∃ σ : A ≃ₐ[L] A, σ ∈ E.fixingSubgroup ∧ ∀ t : T, ((g t : T) : A) = σ t := by
  haveI : IsAlgClosure L A := ⟨‹_›, inferInstance⟩
  haveI : Normal L A := IsAlgClosure.normal L A
  let σ0 : A ≃ₐ[L] A := g.liftNormal A
  have h0 : ∀ t : T, σ0 (t : A) = (g t : A) := fun t => g.liftNormal_commutes A t
  have h0E : ∀ c ∈ T, c ∈ E → σ0 c = c := by
    intro c hcT hcE
    have := h0 ⟨c, hcT⟩
    rw [hg ⟨c, hcT⟩ hcE] at this
    exact this
  let τ : E ≃ₐ[L] E := σ0.restrictNormal E
  have hτ : ∀ x : E, (τ x : A) = σ0 x := fun x => AlgEquiv.restrictNormal_commutes σ0 E x
  let G' : Subgroup (E ≃ₐ[L] E) := T.fixingSubgroup.map (AlgEquiv.restrictNormalHom E)
  have hτG : τ ∈ fixingSubgroup (fixedField G') := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [mem_fixedField_iff] at hx
    apply Subtype.ext
    rw [hτ]
    refine fixed_of_fixes_inter T E (x : A) x.2 (fun ρ hρ => ?_) σ0 h0E
    have hm : AlgEquiv.restrictNormalHom E ρ ∈ G' :=
      ⟨ρ, (IntermediateField.mem_fixingSubgroup_iff _ _).2 hρ, rfl⟩
    have := congrArg Subtype.val (hx _ hm)
    rwa [AlgEquiv.restrictNormalHom_apply] at this
  rw [fixingSubgroup_fixedField] at hτG
  obtain ⟨ρ, hρT, hρτ⟩ := hτG
  replace hρT := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (SetLike.mem_coe.1 hρT)
  have hρE : ∀ x : E, ρ (x : A) = τ x := fun x => by
    rw [← hρτ, AlgEquiv.restrictNormalHom_apply]
  refine ⟨σ0 * ρ⁻¹, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_, fun t => ?_⟩
  · let y : E := τ.symm ⟨x, hx⟩
    have hy : ρ (y : A) = x := by rw [hρE]; simp [y]
    show σ0 (ρ.symm x) = x
    have hs : ρ.symm x = y := by rw [AlgEquiv.symm_apply_eq]; exact hy.symm
    rw [hs, ← hτ]
    simp [y]
  · show _ = σ0 (ρ.symm t)
    have : ρ.symm (t : A) = t := by
      rw [AlgEquiv.symm_apply_eq]; exact (hρT _ t.2).symm
    rw [this, h0]

end G
end PadicSections
