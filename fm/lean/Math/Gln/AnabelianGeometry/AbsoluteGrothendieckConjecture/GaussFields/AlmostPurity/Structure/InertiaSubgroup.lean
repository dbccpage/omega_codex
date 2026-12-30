import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.Values
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.KummerChain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.InertiaPGroup

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

def valuationInertiaSubgroup {N : Type*} [Field N] (K : Subfield N) (v : AddValuation N (WithTop ℝ))
    (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) : Subgroup (N ≃ₐ[K] N) where
  carrier := {σ | ∀ w, 0 ≤ v w → 0 < v (σ w - w)}
  mul_mem' := by
    intro σ τ hs ht w hw
    have he : (σ * τ) w - w = σ (τ w - w) + (σ w - w) := by
      rw [AlgEquiv.mul_apply, map_sub]; ring
    rw [he]
    refine lt_of_lt_of_le (lt_min ?_ (hs w hw)) (AddValuation.map_add v _ _)
    rw [hσ]
    exact ht w hw
  one_mem' := by
    intro w _
    simp
  inv_mem' := by
    intro σ hs w hw
    have he : σ⁻¹ w - w = -(σ⁻¹ (σ w - w)) := by
      rw [map_sub, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]; ring
    show 0 < v (σ⁻¹ w - w)
    rw [he, AddValuation.map_neg, hσ]
    exact hs w hw

theorem valuation_algEquiv_eq_of_le {N : Type*} [Field N] (K : Subfield N) (v : AddValuation N (WithTop ℝ))
    (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) (L : Subfield N) (hKL : K ≤ L) :
    ∀ σ : N ≃ₐ[L] N, ∀ z, v (σ z) = v z := by
  intro σ z
  let τ : N ≃ₐ[K] N := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => σ.commutes ⟨x, hKL x.2⟩)
  exact hσ τ z

theorem inertiaRadicalTowerExists_thm : inertiaRadicalTowerExists := by
  intro N _ p hp v C K _ _ hC hCK hσ hK
  set I := valuationInertiaSubgroup K v hσ with hIdef
  have hcl : Subgroup.closure {σ : N ≃ₐ[K] N | ∀ w, 0 ≤ v w → 0 < v (σ w - w)} = I :=
    Subgroup.closure_eq I
  set T := IntermediateField.fixedField I with hTdef
  have hfix : valuationInertiaFixedField K v = T.toSubfield := by
    unfold valuationInertiaFixedField
    rw [hcl]
  rw [hfix]
  have hvals := galoisValueGroupEq_thm N p v C K hC hσ hK
  have hp0 : 0 < v (p : N) := by
    rw [hC.2.2.2]
    exact_mod_cast one_pos
  have hCr : (C : Set N) ⊆ Set.range (algebraMap K N) := fun c hc => ⟨⟨c, hCK hc⟩, rfl⟩
  have hIp : IsPGroup p I := by
    intro g
    obtain ⟨k, hk⟩ := inertiaIsPGroup_holds K N p v C hCr hvals hp0 g.1 (isOfFinOrder_of_finite _)
      (hσ g.1) g.2
    refine ⟨k, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, ← hk, pow_orderOf_eq_one]
    rfl
  have e : (N ≃ₐ[T] N) ≃* I :=
    (IntermediateField.fixingSubgroupEquiv T).symm.trans
      (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField I))
  have hTp : IsPGroup p (N ≃ₐ[T.toSubfield] N) := by
    show IsPGroup p (N ≃ₐ[T] N)
    exact hIp.of_equiv e.symm
  have hKT : K ≤ T.toSubfield := by
    intro x hx
    show x ∈ T
    rw [IntermediateField.mem_fixedField_iff]
    intro σ _
    exact σ.commutes ⟨x, hx⟩
  have : FiniteDimensional T.toSubfield N := inferInstanceAs (FiniteDimensional T N)
  have : IsGalois T.toSubfield N := inferInstanceAs (IsGalois T N)
  obtain ⟨ζ, hζC, hζ⟩ := hC.2.1
  obtain ⟨r, F, y, hch⟩ := exists_isRadicalTower_of_isPGroup p _ T.toSubfield rfl hTp ⟨ζ, hKT (hCK hζC), hζ⟩
  refine ⟨hKT, r, F, y, hch, fun j hj => ?_⟩
  exact valuation_algEquiv_eq_of_le K v hσ (F j) (hKT.trans (hch.2.2.1 j hj).1)

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
