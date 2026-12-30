import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem algEquiv_pow_apply_eq_of_fixed {L T : Type} [Field L] [Field T] [Algebra L T] (h : T ≃ₐ[L] T) (y : T)
    (hy : h y = y) (m : ℕ) : (h ^ m) y = y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hy, ih]

theorem algEquiv_zpowers_apply_eq_of_fixed {L T : Type} [Field L] [Field T] [Algebra L T] (h : T ≃ₐ[L] T) (y : T)
    (hy : h y = y) : ∀ σ ∈ Subgroup.zpowers h, σ y = y := by
  have : Subgroup.zpowers h ≤ MulAction.stabilizer (T ≃ₐ[L] T) y :=
    (Subgroup.zpowers_le).2 (by rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hy)
  intro σ hσ
  have := MulAction.mem_stabilizer_iff.1 (this hσ)
  rwa [AlgEquiv.smul_def] at this

theorem algEquiv_apply_eq_of_mem_adjoin_fixed {L T : Type} [Field L] [Field T] [Algebra L T] (h : T ≃ₐ[L] T)
    (t : Set T) (ht : ∀ x ∈ t, h x = x) : ∀ x ∈ IntermediateField.adjoin L t, h x = x := by
  have : IntermediateField.adjoin L t ≤ IntermediateField.fixedField (Subgroup.zpowers h) :=
    IntermediateField.adjoin_le_iff.2 fun x hx =>
      (IntermediateField.mem_fixedField_iff _ _).2 (algEquiv_zpowers_apply_eq_of_fixed h x (ht x hx))
  intro x hx
  exact ((IntermediateField.mem_fixedField_iff _ _).1 (this hx)) h (Subgroup.mem_zpowers h)

theorem algEquiv_pow_finrank_apply_eq_of_mem {L T : Type} [Field L] [Field T] [Algebra L T] (E : IntermediateField L T)
    [FiniteDimensional L E] [IsGalois L E] (g : T ≃ₐ[L] T) :
    ∀ x ∈ E, (g ^ Module.finrank L E) x = x := by
  have h1 : (AlgEquiv.restrictNormalHom E g) ^ Module.finrank L E = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]; exact pow_card_eq_one'
  rw [← map_pow] at h1
  exact (AlgEquiv.restrictNormal_eq_one_iff E _).1 h1

end G
end PadicSections

end
