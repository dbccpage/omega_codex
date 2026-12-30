import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Main

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
open AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : Ctx p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

theorem semidirect_conj_action_mul (e f : ArithSemidirectProduct₂ A) (y : X.F) : omK A (e * f) y = omK A e (omK A f y) := by
  apply arithSemidirect_inl_injective A
  rw [← conj_inl_eq_inl_kernelConj, ← conj_inl_eq_inl_kernelConj, ← conj_inl_eq_inl_kernelConj]; group

theorem semidirect_conj_action_inl (d y : X.F) : omK A (SemidirectProduct.inl d) y = d * y * d⁻¹ := by
  rw [kernelConj_apply]; simp

theorem rel_iff_conj_and_equivariant (e : ArithSemidirectProduct₂ A) (e' : ArithSemidirectProduct₂ A') : Rel σ φ e e' ↔
    omS e' = σ * omS e * σ⁻¹ ∧ ∀ y, φ (omK A e y) = omK A' e' (φ y) := Iff.rfl

theorem rel_inl₂ (d : X.F) : Rel (A := A) (A' := A') σ φ (SemidirectProduct.inl d) (SemidirectProduct.inl (φ d)) := by
  rw [rel_iff_conj_and_equivariant]
  refine ⟨by simp [omS], fun y => ?_⟩
  rw [semidirect_conj_action_inl, semidirect_conj_action_inl, map_mul, map_mul, map_inv]

theorem towerTransport_rel_one : Rel (A := A) (A' := A') σ φ 1 1 := by
  have h := rel_inl₂ (A := A) (A' := A') (σ := σ) (φ := φ) 1
  rwa [map_one φ, map_one, map_one] at h

theorem rel_mul_mul {e f : ArithSemidirectProduct₂ A} {e' f' : ArithSemidirectProduct₂ A'} (he : Rel σ φ e e') (hf : Rel σ φ f f') :
    Rel σ φ (e * f) (e' * f') := by
  rw [rel_iff_conj_and_equivariant] at he hf ⊢
  refine ⟨?_, fun y => by rw [semidirect_conj_action_mul, semidirect_conj_action_mul, he.2, hf.2]⟩
  have a1 : omS (e' * f') = omS e' * omS f' := by simp [omS]
  have a2 : omS (e * f) = omS e * omS f := by simp [omS]
  rw [a1, a2, he.1, hf.1]; group

theorem rel_inv_inv {e : ArithSemidirectProduct₂ A} {e' : ArithSemidirectProduct₂ A'} (he : Rel σ φ e e') : Rel σ φ e⁻¹ e'⁻¹ := by
  rw [rel_iff_conj_and_equivariant] at he ⊢
  refine ⟨by rw [galoisPart_inv, galoisPart_inv, he.1]; group, fun y => ?_⟩
  rw [kernelConj_inv, kernelConj_inv]
  apply (omK A' e').injective
  rw [← he.2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem rel_symm_of_rel {e : ArithSemidirectProduct₂ A} {e' : ArithSemidirectProduct₂ A'} (he : Rel σ φ e e') : Rel σ⁻¹ φ.symm e' e := by
  rw [rel_iff_conj_and_equivariant] at he ⊢
  refine ⟨by rw [he.1]; group, fun y => ?_⟩
  apply φ.injective
  rw [he.2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem rel_of_rel_symm {e : ArithSemidirectProduct₂ A} {e' : ArithSemidirectProduct₂ A'} (he : Rel σ⁻¹ φ.symm e' e) : Rel σ φ e e' := by
  have h := rel_symm_of_rel he
  rwa [inv_inv, MulEquiv.symm_symm] at h

theorem rel_right_unique_of_center_trivial (hc : ∀ f : X'.F, (∀ y, f * y = y * f) → f = 1) {e : ArithSemidirectProduct₂ A} {e1 e2 : ArithSemidirectProduct₂ A'}
    (h1 : Rel σ φ e e1) (h2 : Rel σ φ e e2) : e1 = e2 := by
  have hr : e1.right = e2.right := Subtype.ext (h1.1.trans h2.1.symm)
  refine SemidirectProduct.ext ?_ hr
  have h3 : e2.left⁻¹ * e1.left = 1 := by
    refine hc _ fun y => ?_
    have k := (h1.2 (φ.symm (A'.ρ1 e2.right⁻¹ y))).symm.trans (h2.2 _)
    rw [hr, MulEquiv.apply_symm_apply, arithAction_apply_inv] at k
    calc e2.left⁻¹ * e1.left * y = e2.left⁻¹ * (e1.left * y * e1.left⁻¹) * e1.left := by group
      _ = y * (e2.left⁻¹ * e1.left) := by rw [k]; group
  exact (inv_mul_eq_one.1 h3).symm

def hasLocalPartners (A : Arith X) (A' : Arith X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) : Prop :=
  ∀ N : Subgroup X'.F, IsOpen (N : Set X'.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : ArithSemidirectProduct₂ A, omS e ∈ U → ∃ e' : ArithSemidirectProduct₂ A', Rel σ φ e e' ∧ (φ e.left)⁻¹ * e'.left ∈ N

structure towerTransportData (A : Arith X) (A' : Arith X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) : Prop where
  c1 : Continuous φ
  c2 : Continuous φ.symm
  z1 : ∀ f : X.F, (∀ y, f * y = y * f) → f = 1
  z2 : ∀ f : X'.F, (∀ y, f * y = y * f) → f = 1
  l1 : hasLocalPartners A A' σ φ
  l2 : hasLocalPartners A' A σ⁻¹ φ.symm

theorem towerTransportData_symm (h : towerTransportData A A' σ φ) : towerTransportData A' A σ⁻¹ φ.symm :=
  ⟨h.c2, h.c1, h.z2, h.z1, h.l2, by rw [inv_inv, MulEquiv.symm_symm]; exact h.l1⟩

theorem rel_left_unique_of_towerTransportData (h : towerTransportData A A' σ φ) {e1 e2 : ArithSemidirectProduct₂ A} {e' : ArithSemidirectProduct₂ A'}
    (h1 : Rel σ φ e1 e') (h2 : Rel σ φ e2 e') : e1 = e2 := rel_right_unique_of_center_trivial h.z1 (rel_symm_of_rel h1) (rel_symm_of_rel h2)

theorem isOpen_comap_conj₂ (σ : padicAbsGaloisGroup p) {U : Subgroup (padicAbsGaloisGroup p)} (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) :
    IsOpen ((U.comap (MulAut.conj σ).toMonoidHom : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) :=
  hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
