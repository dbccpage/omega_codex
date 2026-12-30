import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open IntermediateField

theorem isGalois_tower_field (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (l : ℕ) (S : Set (B.HPlace K F)) : IsGalois F (twT K F E l S) := by
  unfold twT
  have h1 : ∀ i : {E' : IntermediateField F E // FiniteDimensional F E' ∧ IsGalois F E' ∧
      (∃ a : ℕ, Module.finrank F E' = l ^ a) ∧ twUnramOff K F E S E'}, Normal F i.1 :=
    fun i => i.2.2.1.to_normal
  have h2 : ∀ i : {E' : IntermediateField F E // FiniteDimensional F E' ∧ IsGalois F E' ∧
      (∃ a : ℕ, Module.finrank F E' = l ^ a) ∧ twUnramOff K F E S E'}, Algebra.IsSeparable F i.1 :=
    fun i => i.2.2.1.to_isSeparable
  exact IsGalois.mk

theorem exists_mulEquiv_gal_fixedField_of_ker_eq {F K Q : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K] [Group Q]
    (H : Subgroup Gal(K/F)) [H.Normal] (hH : IsClosed (H : Set Gal(K/F)))
    (nu : Gal(K/F) →* Q) (hs : Function.Surjective nu) (hk : nu.ker = H) :
    ∃ rho : Q ≃* Gal(fixedField H/F), ∀ s, rho (nu s) = AlgEquiv.restrictNormalHom (fixedField H) s := by
  let HC : ClosedSubgroup Gal(K/F) := ⟨H, hH⟩
  haveI : HC.Normal := ‹H.Normal›
  let e1 := QuotientGroup.quotientKerEquivOfSurjective nu hs
  let e2 := QuotientGroup.quotientMulEquivOfEq hk
  let e3 := InfiniteGalois.normalAutEquivQuotient HC
  refine ⟨e1.symm.trans (e2.trans e3), fun s => ?_⟩
  have : e1.symm (nu s) = (QuotientGroup.mk s : Gal(K/F) ⧸ nu.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [MulEquiv.trans_apply, this]
  rfl


theorem fdeg_algebraMap_eq_finrank_mul_fdeg {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E]
    [Algebra k E] [IsScalarTower k F E] (x : F) :
    functionDegree₂ k E (algebraMap F E x) = Module.finrank F E * functionDegree₂ k F x := by
  unfold functionDegree₂
  let K0 := IntermediateField.adjoin k ({x} : Set F)
  let φ : F →ₐ[k] E := IsScalarTower.toAlgHom k F E
  have hE' : IntermediateField.adjoin k ({algebraMap F E x} : Set E) = K0.map φ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [hE']
  have h1 : Module.finrank K0 E = Module.finrank (K0.map φ) E :=
    Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K0 φ).toRingEquiv
      (RingEquiv.refl E) (by ext a; rfl)
  rw [← h1, ← Module.finrank_mul_finrank K0 F E, mul_comm]

theorem fdeg_aut_apply {k E : Type} [Field k] [Field E] [Algebra k E] (σ : E ≃ₐ[k] E) (x : E) :
    functionDegree₂ k E (σ x) = functionDegree₂ k E x := by
  unfold functionDegree₂
  let K0 := IntermediateField.adjoin k ({x} : Set E)
  have hE' : IntermediateField.adjoin k ({σ x} : Set E) = K0.map σ.toAlgHom := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [hE']
  exact (Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K0 σ.toAlgHom).toRingEquiv
      σ.toRingEquiv (by ext a; rfl)).symm

end UltralimitFunctionField
end G
end PadicSections
