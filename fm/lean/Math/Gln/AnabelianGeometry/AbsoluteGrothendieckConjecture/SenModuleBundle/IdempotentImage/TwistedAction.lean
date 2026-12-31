import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.FixedVectors

namespace AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

open AbsoluteGrothendieck.SenModuleBundle.Stmt Matrix

section Dom

variable {K A : Type*} [CommRing K] [CommRing A] [IsDomain A] [Algebra K A] {R : ℕ}

theorem eq_of_senBlockIdempotent_fixed_of_firstHalfCoords_eq {s : A} {T C : Matrix (Fin R) (Fin R) A} {v v' : Fin (R + R) → A} (hs : s ≠ 0)
    (hI : senQuadraticRelation s T C) (hv : (senBlockIdempotent s T C) *ᵥ v = v) (hv' : (senBlockIdempotent s T C) *ᵥ v' = v')
    (h : firstHalfCoords v = firstHalfCoords v') : v = v' := by
  refine ext_firstHalfCoords_lastHalfCoords h (vector_smul_left_cancel hs ?_)
  rw [(senBlockIdempotent_mulVec_eq_self_iff v hs hI).1 hv, (senBlockIdempotent_mulVec_eq_self_iff v' hs hI).1 hv', h]

theorem rho_img (d : A → A) (φ : A →+* A) {s a c : A} {T C U : Matrix (Fin R) (Fin R) A}
    (hs : s ≠ 0) (hac : a * c = 1) (hφs : φ s = a * s) (hI : senQuadraticRelation s T C)
    (hU : U * T.map φ = s • U.map d + T * U) {v : Fin (R + R) → A}
    (hv : (senBlockIdempotent s T C) *ᵥ v = v) :
    (senBlockIdempotent s T C) *ᵥ ((senBlockCocycleMatrix d c U) *ᵥ (fun i => φ (v i))) =
      (senBlockCocycleMatrix d c U) *ᵥ (fun i => φ (v i)) := by
  refine senBlockIdempotent_fixes_cocycle_mulVec d hs hac hI hU ?_
  have h1 := (senBlockIdempotent_mulVec_eq_self_iff v hs hI).1 hv
  have hm : (1 - T).map φ = 1 - T.map φ := by
    change φ.mapMatrix (1 - T) = 1 - φ.mapMatrix T
    rw [map_sub, map_one]
  funext i
  have h2 := congrArg φ (congrFun h1 i)
  rw [RingHom.map_mulVec, hm] at h2
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, hφs] at h2
  exact h2

theorem twisted_action_senBlockConnection (d : Derivation K A A) (φ : A →+* A) {s a c : A}
    {T C C' U : Matrix (Fin R) (Fin R) A} (hs : s ≠ 0) (hds : d s = 1) (hac : a * c = 1)
    (hdc : d c = 0) (hφs : φ s = a * s) (hφd : ∀ f, φ (d f) = c * d (φ f))
    (hI : senQuadraticRelation s T C) (hII : senDerivativeRelation s d T C C')
    (hU : U * T.map φ = s • U.map d + T * U) {v : Fin (R + R) → A}
    (hv : (senBlockIdempotent s T C) *ᵥ v = v) :
    (senBlockCocycleMatrix d c U) *ᵥ (fun i => φ (senBlockConnection d s T C C' v i)) =
      c • senBlockConnection d s T C C' ((senBlockCocycleMatrix d c U) *ᵥ (fun i => φ (v i))) := by
  obtain ⟨hnav, htop⟩ := senBlockConnection_fixed_and_firstHalf d hs hds hI hII hv
  have hz := rho_img d φ hs hac hφs hI hU hv
  obtain ⟨hnaz, htopz⟩ := senBlockConnection_fixed_and_firstHalf d hs hds hI hII hz
  have hL := rho_img d φ hs hac hφs hI hU hnav
  have hR : (senBlockIdempotent s T C) *ᵥ (c • senBlockConnection d s T C C' ((senBlockCocycleMatrix d c U) *ᵥ (fun i => φ (v i)))) =
      c • senBlockConnection d s T C C' ((senBlockCocycleMatrix d c U) *ᵥ (fun i => φ (v i))) := by
    rw [Matrix.mulVec_smul, hnaz]
  refine eq_of_senBlockIdempotent_fixed_of_firstHalfCoords_eq hs hI hL hR ?_
  have hcU : (c • U).map d = c • U.map d := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz, hdc,
      mul_zero, add_zero]
  rw [firstHalfCoords_smul, htopz]
  unfold senBlockCocycleMatrix
  rw [firstHalfCoords_fromBlocks_mulVec, firstHalfCoords_fromBlocks_mulVec, blk_bot, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero,
    add_zero]
  have e1 : firstHalfCoords (fun i => φ (senBlockConnection d s T C C' v i)) =
      c • (fun i => d (φ (firstHalfCoords v i))) - (fun i => φ (lastHalfCoords v i)) := by
    have h := congrArg (fun z : Fin R → A => fun i => φ (z i)) htop
    simp only [Pi.sub_apply, map_sub, hφd] at h
    exact h
  have e2 : (fun i => d (((c • U) *ᵥ firstHalfCoords (fun i => φ (v i))) i)) =
      (c • U.map d) *ᵥ (fun i => φ (firstHalfCoords v i)) + (c • U) *ᵥ (fun i => d (φ (firstHalfCoords v i))) := by
    rw [der_mulVec, hcU]
    rfl
  rw [e1, e2]
  change (c • U) *ᵥ (c • (fun i => d (φ (firstHalfCoords v i))) - (fun i => φ (lastHalfCoords v i))) =
    c • ((c • U.map d) *ᵥ (fun i => φ (firstHalfCoords v i)) + (c • U) *ᵥ (fun i => d (φ (firstHalfCoords v i))) -
      ((c • U.map d) *ᵥ (fun i => φ (firstHalfCoords v i)) + U *ᵥ (fun i => φ (lastHalfCoords v i))))
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub, smul_sub, smul_add]
  abel

end Dom

end AbsoluteGrothendieck.SenModuleBundle.IdempotentImage
