import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open TrivSqZeroExt Matrix
theorem innerDerivationScalarDeformation_holds : InnerDerivationScalarDeformation := by
  intro K M _ _ _ r e A Z t γ u D hA hu hD h hγ
  classical
  let i : K →+* DualNumber K := algebraMap _ _
  let s : DualNumber K := 1 + inr t
  let E : Matrix (Fin r) (Fin r) (DualNumber K) := Z.map inr
  have hs : IsUnit s := isUnit_iff_isUnit_fst.2 (by simp [s])
  have hE : (1 - E) * (1 + E) = 1 := by
    have : E * E = 0 := by ext a b <;> simp [E, mul_apply]
    rw [sub_mul, mul_add, mul_add, this]; simp
  have hM : LinearMap.toMatrix e e A = (1 + E) * (s • u.map i) * (1 - E) := by
    have : E * u.map i * E = 0 := by ext a b <;> simp [E, i, mul_apply, fst_sum, snd_sum, algebraMap_eq_inl]
    rw [Matrix.mul_smul, Matrix.smul_mul, add_mul, mul_sub, add_mul, add_mul, this]
    ext a b
    · rw [show (LinearMap.toMatrix e e A a b).fst = u a b by simp [hu]]
      simp [s, E, i, mul_apply, fst_sum, algebraMap_eq_inl]
    · rw [show (LinearMap.toMatrix e e A a b).snd = D a b by simp [hD], h]
      simp [s, E, i, mul_apply, fst_sum, snd_sum, algebraMap_eq_inl, mul_comm]
  have hd : A.det = s ^ r * i u.det := by
    rw [← LinearMap.det_toMatrix e, hM, det_mul_comm, ← mul_assoc, hE, one_mul, det_smul, Fintype.card_fin, i.map_det]; rfl
  have ht : A.trace _ _ = s * i u.trace := by
    rw [LinearMap.trace_eq_matrix_trace _ e, hM, trace_mul_comm, ← mul_assoc, hE, one_mul, trace_smul, smul_eq_mul]
    simp [trace, map_sum]
  have h0 : u.det ≠ 0 := fun h0 => by
    have := hA.map (LinearMap.det (M := M) (A := DualNumber K))
    rw [hd, h0] at this; simp at this
  rw [hd, ht, mul_pow, mul_left_comm, (hs.pow r).mul_right_inj, ← map_pow] at hγ
  have := congrArg snd hγ
  simpa [i, algebraMap_eq_inl, h0] using this
end ProPGrothendieck.IR.SingleIrreducibleLayer
