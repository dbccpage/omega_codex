import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.ImageIdentities

namespace AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

open AbsoluteGrothendieck.SenModuleBundle.Stmt Matrix

section Der

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {R : ℕ}

theorem der_mulVec (d : Derivation K A A) (M : Matrix (Fin R) (Fin R) A) (v : Fin R → A) :
    (fun i => d ((M *ᵥ v) i)) = M.map d *ᵥ v + M *ᵥ (fun i => d (v i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Pi.add_apply,
    Matrix.map_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem one_sub_map_derivation (d : Derivation K A A) (T : Matrix (Fin R) (Fin R) A) :
    (1 - T).map d = -(T.map d) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.neg_apply, map_sub]
  split_ifs <;> simp

end Der

section Dom

variable {K A : Type*} [CommRing K] [CommRing A] [IsDomain A] [Algebra K A] {R : ℕ}

theorem senBlockConnection_fixed_and_firstHalf (d : Derivation K A A) {s : A} {T C C' : Matrix (Fin R) (Fin R) A}
    {v : Fin (R + R) → A} (hs : s ≠ 0) (hds : d s = 1) (hI : senQuadraticRelation s T C)
    (hII : senDerivativeRelation s d T C C') (hv : (senBlockIdempotent s T C) *ᵥ v = v) :
    (senBlockIdempotent s T C) *ᵥ (senBlockConnection d s T C C' v) = senBlockConnection d s T C C' v ∧
      firstHalfCoords (senBlockConnection d s T C C' v) = (fun i => d (firstHalfCoords v i)) - lastHalfCoords v := by
  have h1 := (senBlockIdempotent_mulVec_eq_self_iff v hs hI).1 hv
  have h2 := mulVec_lastHalf_eq_mulVec_firstHalf v hs hI h1
  have hc := mul_comm_of_senQuadraticRelation hs hI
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
  have hbot : lastHalfCoords (senBlockConnection d s T C C' v) = C *ᵥ (fun i => d (firstHalfCoords v i)) +
      (1 - T) *ᵥ (fun i => d (lastHalfCoords v i)) + (C' *ᵥ firstHalfCoords v + C *ᵥ lastHalfCoords v) := by
    unfold senBlockConnection senBlockIdempotent senConnectionMatrix
    rw [lastHalfCoords_add, blk_bot, blk_bot]
    rfl
  have htop' : firstHalfCoords (senBlockConnection d s T C C' v) = (fun i => d (firstHalfCoords v i)) - lastHalfCoords v := by
    rw [htop, h3, h2]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  refine ⟨(senBlockIdempotent_mulVec_eq_self_iff _ hs hI).2 ?_, htop'⟩
  rw [hbot, htop']
  set dm : Fin R → A := fun i => d (firstHalfCoords v i)
  set m := firstHalfCoords v
  set y := lastHalfCoords v
  have k1 : ((1 - T) * T) *ᵥ dm + (1 - T) *ᵥ ((1 - T) *ᵥ dm) = (1 - T) *ᵥ dm := by
    rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
    congr 1
    noncomm_ring
  have k2 : C *ᵥ ((1 - T) *ᵥ m) = ((1 - T) * C) *ᵥ m := by
    rw [Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hc]
  have k3 : ((1 - T) * (T.map d - C)) *ᵥ m = (1 - T) *ᵥ (T.map d *ᵥ m) - ((1 - T) * C) *ᵥ m := by
    rw [Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_sub (1 - T) dm y, ← k1]
  rw [smul_add, smul_add, smul_add, ← Matrix.smul_mulVec s C dm, ← hI,
    ← Matrix.mulVec_smul (1 - T) s, h3, ← Matrix.smul_mulVec s C', ← hII,
    ← Matrix.mulVec_smul C s y, h1, k2, k3, Matrix.mulVec_sub, Matrix.mulVec_sub]
  abel

theorem senBlockIdempotent_fixes_cocycle_mulVec (d : A → A) {s a c : A} {T C T' U : Matrix (Fin R) (Fin R) A}
    {x : Fin (R + R) → A} (hs : s ≠ 0) (hac : a * c = 1) (hI : senQuadraticRelation s T C)
    (hU : U * T' = s • U.map d + T * U) (hx : (a * s) • lastHalfCoords x = (1 - T') *ᵥ firstHalfCoords x) :
    (senBlockIdempotent s T C) *ᵥ ((senBlockCocycleMatrix d c U) *ᵥ x) = (senBlockCocycleMatrix d c U) *ᵥ x := by
  rw [senBlockIdempotent_mulVec_eq_self_iff _ hs hI]
  unfold senBlockCocycleMatrix
  rw [firstHalfCoords_fromBlocks_mulVec, blk_bot, Matrix.zero_mulVec, add_zero]
  have hy : s • lastHalfCoords x = c • ((1 - T') *ᵥ firstHalfCoords x) := by
    rw [← hx, smul_smul, show c * (a * s) = s by rw [← mul_assoc, mul_comm c a, hac, one_mul]]
  calc s • ((c • U.map d) *ᵥ firstHalfCoords x + U *ᵥ lastHalfCoords x)
      = c • ((s • U.map d + U * (1 - T')) *ᵥ firstHalfCoords x) := by
        rw [smul_add, Matrix.smul_mulVec, smul_comm s c, ← Matrix.mulVec_smul U s, hy,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec s (U.map d), ← smul_add,
          Matrix.add_mulVec]
    _ = c • (((1 - T) * U) *ᵥ firstHalfCoords x) := by
        congr 2
        rw [Matrix.mul_sub, Matrix.mul_one, hU, Matrix.sub_mul, Matrix.one_mul]
        abel
    _ = (1 - T) *ᵥ ((c • U) *ᵥ firstHalfCoords x) := by
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

end Dom

end AbsoluteGrothendieck.SenModuleBundle.IdempotentImage
