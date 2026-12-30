import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.FixedVectors

namespace AbsoluteGrothendieck.UniformSenBounds.Core.ConnectionBoundedness

open AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenModuleBundle.IdempotentImage Matrix

section Idem

variable {A : Type*} [CommRing A] {R : ℕ}

theorem hypI_of_idem {s : A} {T C : Matrix (Fin R) (Fin R) A}
    (h : senBlockIdempotent s T C * senBlockIdempotent s T C = senBlockIdempotent s T C) : senQuadraticRelation s T C := by
  unfold senBlockIdempotent at h
  rw [reindex_finSumFinEquiv_mul] at h
  have h' := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
  rw [Matrix.fromBlocks_multiply] at h'
  have h11 := congrArg Matrix.toBlocks₁₁ h'
  simp only [Matrix.toBlocks_fromBlocks₁₁] at h11
  rw [Matrix.smul_mul, Matrix.one_mul] at h11
  unfold senQuadraticRelation
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add, add_comm]
  exact h11.symm

end Idem

section Dom

variable {K A : Type*} [CommRing K] [CommRing A] [IsDomain A] [Algebra K A] {R : ℕ}

theorem top_connection_of_fixed (d : Derivation K A A) {s : A} {T C C' : Matrix (Fin R) (Fin R) A}
    {v : Fin (R + R) → A} (hs : s ≠ 0) (hds : d s = 1) (hI : senQuadraticRelation s T C)
    (hv : (senBlockIdempotent s T C) *ᵥ v = v) :
    firstHalfCoords (senBlockConnection d s T C C' v) = (fun i => d (firstHalfCoords v i)) - lastHalfCoords v := by
  have h1 := (senBlockIdempotent_mulVec_eq_self_iff v hs hI).1 hv
  have h2 := mulVec_lastHalf_eq_mulVec_firstHalf v hs hI h1
  have h3 : s • (fun i => d (lastHalfCoords v i)) =
      (1 - T) *ᵥ (fun i => d (firstHalfCoords v i)) - T.map d *ᵥ firstHalfCoords v - lastHalfCoords v := by
    have e0 := congrArg (fun z : Fin R → A => fun i => d (z i)) h1
    rw [der_mulVec, one_sub_map_derivation, Matrix.neg_mulVec] at e0
    have e1 : (fun i => d ((s • lastHalfCoords v) i)) =
        s • (fun i => d (lastHalfCoords v i)) + lastHalfCoords v := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, hds, Pi.add_apply]
      ring
    rw [e1] at e0
    calc s • (fun i => d (lastHalfCoords v i))
        = (s • (fun i => d (lastHalfCoords v i)) + lastHalfCoords v) - lastHalfCoords v := by abel
      _ = _ := by rw [e0]; abel
  have htop : firstHalfCoords (senBlockConnection d s T C C' v) = T *ᵥ (fun i => d (firstHalfCoords v i)) +
      s • (fun i => d (lastHalfCoords v i)) + ((T.map d - C) *ᵥ firstHalfCoords v + T *ᵥ lastHalfCoords v) := by
    unfold senBlockConnection senBlockIdempotent senConnectionMatrix
    rw [firstHalfCoords_add, firstHalfCoords_fromBlocks_mulVec, firstHalfCoords_fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [htop, h3, h2]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

end Dom

end AbsoluteGrothendieck.UniformSenBounds.Core.ConnectionBoundedness
