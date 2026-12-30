import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SimpleModuleClasses.Twist

namespace AbsoluteGrothendieck.HolonomyTower.SimpleObjectsUpToShift
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k}

theorem der_map_zero (h : Der E) : E 0 = 0 := by
  have := h.1 0 0
  simpa using this
theorem der_map_one (h : Der E) : E 1 = 0 := by
  have := h.2 1 1
  simpa using this
def omD (h : Der E) : k →+* DualNumber k where
  toFun := fun a => TrivSqZeroExt.inl a + TrivSqZeroExt.inr (E a)
  map_one' := by ext <;> simp [der_map_one h]
  map_zero' := by ext <;> simp [der_map_zero h]
  map_add' := fun a b => by ext <;> simp [h.1]
  map_mul' := fun a b => by
    ext
    · simp
    · simp [h.2]; ring

theorem der_det_eq_trace_mul_det_jacobi (h : Der E) {t : ℕ} (P C : Matrix (Fin t) (Fin t) k) (hP : P.map E = P * C) :
    E P.det = C.trace * P.det := by
  let i : k →+* DualNumber k := algebraMap k (DualNumber k)
  have h1 : (omD h).mapMatrix P = i.mapMatrix P * (1 + (DualNumber.eps : DualNumber k) • i.mapMatrix C) := by
    rw [mul_add, mul_one, Matrix.mul_smul, ← map_mul, ← hP]
    ext a b
    · simp [omD, i, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [omD, i, TrivSqZeroExt.algebraMap_eq_inl]
  have h2 := congrArg Matrix.det h1
  rw [← RingHom.map_det, Matrix.det_mul, ← RingHom.map_det, Matrix.det_one_add_smul] at h2
  have h3 := congrArg TrivSqZeroExt.snd h2
  have h4 : (i.mapMatrix C).trace = i C.trace := by
    simp [Matrix.trace, map_sum]
  rw [h4, pow_two, DualNumber.eps_mul_eps, mul_zero, add_zero] at h3
  have h5 : TrivSqZeroExt.snd (omD h P.det) = E P.det := by simp [omD]
  rw [h5] at h3
  rw [h3]
  simp [i, TrivSqZeroExt.algebraMap_eq_inl, mul_comm]

theorem exists_der_eq_mul_of_classTwist_eq (h : Der E) (S : Sm E) (a : k) (hS : classTwist a S.cl = S.cl) :
    ∃ (f : k) (j : ℤ), f ≠ 0 ∧ E f = ((S.t : k) * a + (j : k)) * f := by
  classical
  obtain ⟨j, P, hP⟩ := rel_of_cl_eq (show (simpleModuleTwist a S).cl = S.cl from hS)
  let Q : Matrix (Fin S.t) (Fin S.t) k := LinearMap.toMatrix' (P : (Fin S.t → k) →ₗ[k] (Fin S.t → k))
  have hQ : ∀ v, P v = Q.mulVec v := fun v => by
    simp [Q, LinearMap.toMatrix'_mulVec]
  have hu : IsUnit Q.det := by
    have := LinearEquiv.isUnit_det' P
    simpa [Q, LinearMap.det_toMatrix'] using this
  have hE : Q.map E = Q * (S.B + a • 1) - S.B * Q - (j : k) • Q := by
    ext r c
    have := congrFun (hP (Pi.single c 1)) r
    rw [hQ, hQ] at this
    have h0 : nb E (S.B + a • 1) (Pi.single c 1) = (S.B + a • 1).mulVec (Pi.single c 1) := by
      funext l
      by_cases hl : l = c
      · subst hl; simp [nb, der_map_one h]
      · simp [nb, Pi.single_eq_of_ne hl, der_map_zero h]
    change Q.mulVec (nb E (S.B + a • 1) (Pi.single c 1)) r = _ at this
    rw [h0, Matrix.mulVec_mulVec] at this
    simp only [nb, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply,
      smul_eq_mul] at this
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, this]
    have h9 : S.B.mulVec (Q.col c) r = (S.B * Q) r c := rfl
    rw [h9]
    ring
  have hC : Q.map E = Q * (S.B + a • 1 - Q⁻¹ * S.B * Q - (j : k) • 1) := by
    rw [hE, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul, Matrix.mul_smul,
      mul_one]
  refine ⟨Q.det, -(S.t * j), hu.ne_zero, ?_⟩
  rw [der_det_eq_trace_mul_det_jacobi h _ _ hC, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_cycle,
    Matrix.mul_nonsing_inv _ hu, one_mul]
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

theorem twistsAndConjugatesExist_holds₂ : TwistsAndConjugatesExist := fun _ _ _ _ h => ⟨classTwist, classConjugate, acts_classTwist_classConjugate, exists_der_eq_mul_of_classTwist_eq h⟩

end
end AbsoluteGrothendieck.HolonomyTower.SimpleObjectsUpToShift
