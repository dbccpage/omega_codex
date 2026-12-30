import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.SeparableFixedField

noncomputable section

namespace PadicSections
namespace G

theorem fixes_of_fixes_inf_separableClosure {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] (E0 : IntermediateField L A) (σ : A ≃ₐ[L] A)
    (hσ : ∀ x ∈ E0 ⊓ separableClosure L A, σ x = x) : ∀ x ∈ E0, σ x = x := by
  intro x hx
  obtain ⟨n, hn⟩ := pow_sep (L := L) x
  apply algEquiv_fixes_of_fixes_pow_expChar_pow σ x n
  apply hσ
  exact IntermediateField.mem_inf.2 ⟨pow_mem hx _, (mem_separableClosure_iff).2 hn⟩

theorem mem_of_fixes_separableFixedField {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] (N : Subgroup (A ≃ₐ[L] A)) (hN : IsOpen (N : Set (A ≃ₐ[L] A)))
    (σ : A ≃ₐ[L] A) (hσ : ∀ x ∈ separableFixedField N, σ x = x) : σ ∈ N := by
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  have : Normal L A := IsAlgClosure.normal L A
  obtain ⟨E0, hE0f, hE0⟩ := (krullTopology_mem_nhds_one_iff L A _).1 (hN.mem_nhds N.one_mem)
  set Ls := separableClosure L A
  set Es := E0 ⊓ Ls
  have hEsE : Es ≤ E0 := inf_le_left
  have : FiniteDimensional L Es :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hEsE).toLinearMap
      (IntermediateField.inclusion_injective hEsE)
  set K := IntermediateField.normalClosure L Es A
  have hKLs : K ≤ Ls := (IntermediateField.normalClosure_le_iff_of_normal).2 inf_le_right
  have : Algebra.IsSeparable L K := (le_separableClosure_iff L A K).1 hKLs
  have : IsGalois L K := ⟨⟩
  have hKN : ∀ τ : A ≃ₐ[L] A, (∀ x ∈ K, τ x = x) → τ ∈ N := fun τ hτ =>
    hE0 ((IntermediateField.mem_fixingSubgroup_iff _ _).2
      (fixes_of_fixes_inf_separableClosure E0 τ (fun x hx => hτ x (IntermediateField.le_normalClosure Es hx))))
  let H : Subgroup (K ≃ₐ[L] K) := N.map (AlgEquiv.restrictNormalHom K)
  have hres : AlgEquiv.restrictNormalHom K σ ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    apply hσ
    rw [mem_sepFix]
    refine ⟨fun u hu => ?_, ?_⟩
    · have := (IntermediateField.mem_fixedField_iff H y).1 hy _ ⟨u, hu, rfl⟩
      rw [← AlgEquiv.restrictNormalHom_apply K u y, this]
    · exact (mem_separableClosure_iff).1 (hKLs y.2)
  obtain ⟨n, hn, hnσ⟩ := hres
  have hfix : n⁻¹ * σ ∈ N := hKN _ (fun x hx => by
    have h1 := congrArg (fun g : K ≃ₐ[L] K => ((g ⟨x, hx⟩ : K) : A)) hnσ
    simp only [AlgEquiv.restrictNormalHom_apply] at h1
    change n.symm (σ x) = x
    rw [← h1]
    exact n.symm_apply_apply x)
  have := N.mul_mem hn hfix
  rwa [mul_inv_cancel_left] at this

end G
end PadicSections
