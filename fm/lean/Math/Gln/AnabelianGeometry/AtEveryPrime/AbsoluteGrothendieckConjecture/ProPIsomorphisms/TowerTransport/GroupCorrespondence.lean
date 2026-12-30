import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.GroupCorrespondence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.LinearForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
open AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

theorem semidirect_conj_action_mul_atEveryPrime (e f : ArithSemidirectProduct₂AtEveryPrime A) (y : X.F) : omKAtEveryPrime A (e * f) y = omKAtEveryPrime A e (omKAtEveryPrime A f y) := by
  apply arithSemidirect_inl_injective_atEveryPrime A
  rw [← conj_inl_eq_inl_kernelConj_atEveryPrime, ← conj_inl_eq_inl_kernelConj_atEveryPrime, ← conj_inl_eq_inl_kernelConj_atEveryPrime]; group

theorem semidirect_conj_action_inl_atEveryPrime (d y : X.F) : omKAtEveryPrime A (SemidirectProduct.inl d) y = d * y * d⁻¹ := by
  rw [kernelConj_apply_atEveryPrime]; simp

theorem rel_iff_conj_and_equivariant_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (e' : ArithSemidirectProduct₂AtEveryPrime A') : RelAtEveryPrime σ φ e e' ↔
    omSAtEveryPrime e' = σ * omSAtEveryPrime e * σ⁻¹ ∧ ∀ y, φ (omKAtEveryPrime A e y) = omKAtEveryPrime A' e' (φ y) := Iff.rfl

theorem rel_inl₂_atEveryPrime (d : X.F) : RelAtEveryPrime (A := A) (A' := A') σ φ (SemidirectProduct.inl d) (SemidirectProduct.inl (φ d)) := by
  rw [rel_iff_conj_and_equivariant_atEveryPrime]
  refine ⟨by simp [omSAtEveryPrime], fun y => ?_⟩
  rw [semidirect_conj_action_inl_atEveryPrime, semidirect_conj_action_inl_atEveryPrime, map_mul, map_mul, map_inv]

theorem towerTransport_rel_one_atEveryPrime : RelAtEveryPrime (A := A) (A' := A') σ φ 1 1 := by
  have h := rel_inl₂_atEveryPrime (A := A) (A' := A') (σ := σ) (φ := φ) 1
  rwa [map_one φ, map_one, map_one] at h

theorem rel_mul_mul_atEveryPrime {e f : ArithSemidirectProduct₂AtEveryPrime A} {e' f' : ArithSemidirectProduct₂AtEveryPrime A'} (he : RelAtEveryPrime σ φ e e') (hf : RelAtEveryPrime σ φ f f') :
    RelAtEveryPrime σ φ (e * f) (e' * f') := by
  rw [rel_iff_conj_and_equivariant_atEveryPrime] at he hf ⊢
  refine ⟨?_, fun y => by rw [semidirect_conj_action_mul_atEveryPrime, semidirect_conj_action_mul_atEveryPrime, he.2, hf.2]⟩
  have a1 : omSAtEveryPrime (e' * f') = omSAtEveryPrime e' * omSAtEveryPrime f' := by simp [omSAtEveryPrime]
  have a2 : omSAtEveryPrime (e * f) = omSAtEveryPrime e * omSAtEveryPrime f := by simp [omSAtEveryPrime]
  rw [a1, a2, he.1, hf.1]; group

theorem rel_inv_inv_atEveryPrime {e : ArithSemidirectProduct₂AtEveryPrime A} {e' : ArithSemidirectProduct₂AtEveryPrime A'} (he : RelAtEveryPrime σ φ e e') : RelAtEveryPrime σ φ e⁻¹ e'⁻¹ := by
  rw [rel_iff_conj_and_equivariant_atEveryPrime] at he ⊢
  refine ⟨by rw [galoisPart_inv_atEveryPrime, galoisPart_inv_atEveryPrime, he.1]; group, fun y => ?_⟩
  rw [kernelConj_inv_atEveryPrime, kernelConj_inv_atEveryPrime]
  apply (omKAtEveryPrime A' e').injective
  rw [← he.2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem rel_symm_of_rel_atEveryPrime {e : ArithSemidirectProduct₂AtEveryPrime A} {e' : ArithSemidirectProduct₂AtEveryPrime A'} (he : RelAtEveryPrime σ φ e e') : RelAtEveryPrime σ⁻¹ φ.symm e' e := by
  rw [rel_iff_conj_and_equivariant_atEveryPrime] at he ⊢
  refine ⟨by rw [he.1]; group, fun y => ?_⟩
  apply φ.injective
  rw [he.2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem rel_of_rel_symm_atEveryPrime {e : ArithSemidirectProduct₂AtEveryPrime A} {e' : ArithSemidirectProduct₂AtEveryPrime A'} (he : RelAtEveryPrime σ⁻¹ φ.symm e' e) : RelAtEveryPrime σ φ e e' := by
  have h := rel_symm_of_rel_atEveryPrime he
  rwa [inv_inv, MulEquiv.symm_symm] at h

theorem rel_right_unique_of_center_trivial_atEveryPrime (hc : ∀ f : X'.F, (∀ y, f * y = y * f) → f = 1) {e : ArithSemidirectProduct₂AtEveryPrime A} {e1 e2 : ArithSemidirectProduct₂AtEveryPrime A'}
    (h1 : RelAtEveryPrime σ φ e e1) (h2 : RelAtEveryPrime σ φ e e2) : e1 = e2 := by
  have hr : e1.right = e2.right := Subtype.ext (h1.1.trans h2.1.symm)
  refine SemidirectProduct.ext ?_ hr
  have h3 : e2.left⁻¹ * e1.left = 1 := by
    refine hc _ fun y => ?_
    have k := (h1.2 (φ.symm (A'.ρ1 e2.right⁻¹ y))).symm.trans (h2.2 _)
    rw [hr, MulEquiv.apply_symm_apply, arithAction_apply_inv_atEveryPrime] at k
    calc e2.left⁻¹ * e1.left * y = e2.left⁻¹ * (e1.left * y * e1.left⁻¹) * e1.left := by group
      _ = y * (e2.left⁻¹ * e1.left) := by rw [k]; group
  exact (inv_mul_eq_one.1 h3).symm

def hasLocalPartnersAtEveryPrime (A : ArithAtEveryPrime X) (A' : ArithAtEveryPrime X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) : Prop :=
  ∀ N : Subgroup X'.F, IsOpen (N : Set X'.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : ArithSemidirectProduct₂AtEveryPrime A, omSAtEveryPrime e ∈ U → ∃ e' : ArithSemidirectProduct₂AtEveryPrime A', RelAtEveryPrime σ φ e e' ∧ (φ e.left)⁻¹ * e'.left ∈ N

structure towerTransportDataAtEveryPrime (A : ArithAtEveryPrime X) (A' : ArithAtEveryPrime X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) : Prop where
  c1 : Continuous φ
  c2 : Continuous φ.symm
  z1 : ∀ f : X.F, (∀ y, f * y = y * f) → f = 1
  z2 : ∀ f : X'.F, (∀ y, f * y = y * f) → f = 1
  l1 : hasLocalPartnersAtEveryPrime A A' σ φ
  l2 : hasLocalPartnersAtEveryPrime A' A σ⁻¹ φ.symm

theorem towerTransportData_symm_atEveryPrime (h : towerTransportDataAtEveryPrime A A' σ φ) : towerTransportDataAtEveryPrime A' A σ⁻¹ φ.symm :=
  ⟨h.c2, h.c1, h.z2, h.z1, h.l2, by rw [inv_inv, MulEquiv.symm_symm]; exact h.l1⟩

theorem rel_left_unique_of_towerTransportData_atEveryPrime (h : towerTransportDataAtEveryPrime A A' σ φ) {e1 e2 : ArithSemidirectProduct₂AtEveryPrime A} {e' : ArithSemidirectProduct₂AtEveryPrime A'}
    (h1 : RelAtEveryPrime σ φ e1 e') (h2 : RelAtEveryPrime σ φ e2 e') : e1 = e2 := rel_right_unique_of_center_trivial_atEveryPrime h.z1 (rel_symm_of_rel_atEveryPrime h1) (rel_symm_of_rel_atEveryPrime h2)

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
