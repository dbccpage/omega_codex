import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTransfer.CosetRestrictionBijectiveKey
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GaloisKeyTransferCosetRestriction

open IntermediateField

variable {L T : Type} [Field L] [Field T] [Algebra L T]

theorem res_coset {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H) (hN : (H₁.subgroupOf H).Normal)
    (s t : H) (hst : (s : H ⧸ H₁.subgroupOf H) = t) :
    (letI := alg h1; res h1 hN s) = res h1 hN t := by
  let _ := alg h1
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hst
  ext x
  rw [res_apply, res_apply]
  have hw := (mem_fixedField_iff _ _).1 x.2 _ hst
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, AlgEquiv.aut_inv] at hw
  have h3 := congrArg (s : T ≃ₐ[L] T) hw
  rw [AlgEquiv.apply_symm_apply] at h3
  exact h3.symm

theorem res_sec_bij [IsGalois L T] {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H)
    (hH : IsClosed (H : Set (T ≃ₐ[L] T))) (hH₁ : IsClosed (H₁ : Set (T ≃ₐ[L] T)))
    (hN : (H₁.subgroupOf H).Normal) (σ : H ⧸ H₁.subgroupOf H → H)
    (hσ : ∀ q, (σ q : H ⧸ H₁.subgroupOf H) = q) :
    Function.Bijective (fun q => letI := alg h1; res h1 hN (σ q)) := by
  let _ := alg h1
  constructor
  · intro q q' he
    rw [← hσ q, ← hσ q']
    exact res_inj h1 hH₁ hN _ _ he
  · intro τ
    obtain ⟨t, ht⟩ := res_surj h1 hH hN τ
    exact ⟨(t : H ⧸ H₁.subgroupOf H), (res_coset h1 hN _ _ (hσ _)).trans ht⟩

theorem norm_eq_prod_coset_representatives [IsGalois L T] {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H)
    (hH : IsClosed (H : Set (T ≃ₐ[L] T))) (hH₁ : IsClosed (H₁ : Set (T ≃ₐ[L] T)))
    (hN : (H₁.subgroupOf H).Normal) [Fintype (H ⧸ H₁.subgroupOf H)]
    (σ : H ⧸ H₁.subgroupOf H → H) (hσ : ∀ q, (σ q : H ⧸ H₁.subgroupOf H) = q)
    (h : fixedField H₁) :
    ((letI := alg h1; PadicSections.K.ConjugateProduct (fixedField H) h : fixedField H₁) : T) =
      ∏ q, ((σ q : H) : T ≃ₐ[L] T) (h : T) := by
  let _ := alg h1
  classical
  have hb := res_sec_bij h1 hH hH₁ hN σ hσ
  have : Finite (fixedField H₁ ≃ₐ[fixedField H] fixedField H₁) :=
    Finite.of_surjective _ hb.2
  let _ := Fintype.ofFinite (fixedField H₁ ≃ₐ[fixedField H] fixedField H₁)
  unfold PadicSections.K.ConjugateProduct
  rw [finprod_eq_prod_of_fintype]
  rw [← Fintype.prod_bijective _ hb (fun q => res h1 hN (σ q) h) (fun τ => τ h) (fun _ => rfl)]
  rw [IntermediateField.coe_prod]
  rfl

end GaloisKeyTransferCosetRestriction
end G
end PadicSections

end
