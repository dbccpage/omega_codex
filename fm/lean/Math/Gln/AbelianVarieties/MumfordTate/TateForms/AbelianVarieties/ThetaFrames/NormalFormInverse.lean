import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.SeparatingCharacteristics
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.HolomorphicBlocks

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

open Je

theorem form_eq_of_symplectic_move (hβ : IsSymplecticMatrix β) {p p' : Ix3 g d e → FactorCharacteristic g} (hm : Move β p p') (h : Act β Ω u A)
    {κ : ℕ} {P} (hP : MvPolynomial.IsHomogeneous P κ) (s) :
    HodgeLocusAuxFunction κ P p w s Ω = HodgeLocusAuxFunction κ P p' (ev w β) s u := by
  obtain ⟨c, c0, hsup, hc⟩ := hm Ω u A h
  obtain ⟨b, D, sy, hD, hO, hx⟩ := act_blk hβ h
  have A0 : A.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 h.2.2.1).ne_zero
  have jm := fun i => jets_move (A := A) (c := c) (p := p i) (p' := p' i)
    (sy.smul (Real.pi * I : ℂ)) h.1 h.2.1 fun v => by
      obtain ⟨x, rfl⟩ := h.2.1.mulVec_bijective.2 v
      have e := hc i x
      have r : rc (qr (zq β) *ᵥ x) = β.map (↑) *ᵥ rc x := by
        ext; simp [rc, qr, zq, mulVec, dotProduct]
      rw [(sec_eq h.1 _).2, (sec_eq h.2.1 _).2, show rc (fs (qr (zq β) *ᵥ x)) = fs (rc _) from rfl, r,
        hx, mulVec_mulVec _ (NormalizedPeriodMatrix Ω), act_eq h, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        mulVec_add, mulVec_mulVec, mulVec_mulVec _ Aᵀ b, mul_eq_one_comm.1 hD, one_mulVec,
        add_dotProduct, mul_add, exp_add, dotProduct_comm (_ *ᵥ _),
        show fs (rc x) = rc (fs x) from rfl] at e
      refine mul_left_cancel₀ (exp_ne_zero (Real.pi * I * (rc (fs x) ⬝ᵥ NormalizedPeriodMatrix u *ᵥ rc x))) ?_
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
      linear_combination -e
  have j0 := fun i => (jm i).1
  have e1 : c ^ 2 • ScaledThetaMatrixD u (p' ∘ .inl) = ScaledThetaMatrixD Ω (p ∘ .inl) * A := by
    ext j i
    simp only [ScaledThetaMatrixD, Matrix.smul_apply, of_apply, Matrix.mul_apply, Function.comp, sub_mul, mul_assoc, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← fun i => (jm i).2.1, ← j0]
    ring
  have e2 : c ^ 2 • ScaledThetaMatrixQ u (p' ∘ .inl) = Aᵀ * ScaledThetaMatrixQ Ω (p ∘ .inl) * A
      + (jt Ω (p (.inl none)) [] ^ 2 * (2 * Real.pi * I)) • (Aᵀ * b) := by
    ext l i
    have := (jm (.inl none)).2.2 l i
    have q : (Aᵀ * ScaledThetaMatrixQ Ω (p ∘ .inl) * A) l i = jt Ω (p (.inl none)) [] *
        ∑ j, (∑ i, jt Ω (p (.inl none)) [i, j] * A i l) * A j i
        - (∑ j, jt Ω (p (.inl none)) [j] * A j l) * ∑ j, jt Ω (p (.inl none)) [j] * A j i := by
      simp only [ScaledThetaMatrixQ, of_apply, Matrix.mul_apply, Function.comp, transpose_apply, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [Matrix.add_apply, q, ← (jm _).2.1, ← (jm _).2.1]
    simp only [ScaledThetaMatrixQ, Matrix.smul_apply, of_apply, Function.comp, smul_eq_mul, ← j0] at this ⊢
    linear_combination c * jt u (p' (.inl none)) [] * this
  have e3 : (c ^ 2) ^ g * (ScaledThetaMatrixD u (p' ∘ .inl)).det = (ScaledThetaMatrixD Ω (p ∘ .inl)).det * A.det := by
    rw [← det_mul, ← e1, det_smul, Fintype.card_fin]
  have e4 : (c ^ 2) ^ g • (A * (ScaledThetaMatrixD u (p' ∘ .inl)).adjugate)
      = (c ^ 2 * A.det) • (ScaledThetaMatrixD Ω (p ∘ .inl)).adjugate := by
    have := congrArg (fun M => A * adjugate M) e1
    simp only [adjugate_smul, adjugate_mul_distrib, ← mul_assoc, mul_adjugate, Fintype.card_fin,
      smul_mul_assoc, one_mul, mul_smul_comm] at this
    rw [mul_smul, ← this, smul_smul]
    cases g with
    | zero => exact Subsingleton.elim _ _
    | succ g => rw [Nat.add_sub_cancel, pow_succ' (c ^ 2)]
  obtain ⟨t, ht⟩ : ∃ t, t * A.det = c ^ 2 * (c ^ 2) ^ g := ⟨_, div_mul_cancel₀ _ A0⟩
  have e5 : dn Ω (p ∘ .inl) = t * dn u (p' ∘ .inl) := mul_right_cancel₀ A0 (by
    simp only [dn, Function.comp_apply, ← j0]
    linear_combination (-(c * jt u (p' (.inl none)) []) ^ 2) * e3
      - jt u (p' (.inl none)) [] ^ 2 * (ScaledThetaMatrixD u (p' ∘ .inl)).det * ht)
  have e6 : t • (A * (ScaledThetaMatrixD u (p' ∘ .inl)).adjugate) = c ^ 4 • (ScaledThetaMatrixD Ω (p ∘ .inl)).adjugate :=
    smul_right_injective _ A0 (by
      simp only [smul_smul, mul_comm A.det t, ht]
      rw [mul_smul, e4, smul_smul]; congr 1; ring)
  have e7 : ScaledInverseBlockMatrix Ω (p ∘ .inl) = t • (blk A 0 (-(2 * Real.pi * I) • b) D * ScaledInverseBlockMatrix u (p' ∘ .inl)) := by
    have a1 := congrArg (fun M => D * M * (ScaledThetaMatrixD u (p' ∘ .inl)).adjugate) e2
    have a2 := congrArg (fun M => D * Mᵀ) e1
    have a3 := congrArg (fun M => ScaledThetaMatrixQ Ω (p ∘ .inl) * M) e6
    have a4 : t * (ScaledThetaMatrixD u (p' ∘ .inl)).det = c ^ 2 * (ScaledThetaMatrixD Ω (p ∘ .inl)).det :=
      mul_right_cancel₀ A0 (by linear_combination c ^ 2 * e3 + (ScaledThetaMatrixD u (p' ∘ .inl)).det * ht)
    simp only [transpose_mul, transpose_smul, mul_add, add_mul, ← mul_assoc, hD, one_mul,
      mul_smul_comm, smul_mul_assoc, ← j0] at a1 a2 a3
    rw [ScaledInverseBlockMatrix, ScaledInverseBlockMatrix, blk_mul, blk_smul]
    simp only [Function.comp_apply, ← j0, mul_zero, zero_mul, add_zero, zero_add, smul_zero,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc]
    generalize jt u (p' (.inl none)) [] = f at a1 ⊢
    congr 1
    · linear_combination (norm := module) (-f ^ 4) • e6
    · refine smul_right_injective _ (pow_ne_zero 2 c0) ?_
      beta_reduce
      linear_combination (norm := module) (-(t * f ^ 2)) • a1 - f ^ 2 • a3
    · rw [smul_smul, a4, ← a2, smul_smul, mul_comm]
  have e8 : vec Ω p w s = fun i => c * t ^ Fintype.card J * vec u p' (ev w β) s i := by
    funext i
    rcases i with _ | _ | i <;> simp only [vec, ← j0, e5, mul_pow]
    · ring
    · rw [num, num, show (fun i => ((ev w β i : ℤ) : ℂ)) = _ from ev_map (Int.castRingHom ℂ) w β,
        ev_mul, ← mul_assoc (β.map _), show β.map (Int.castRingHom ℂ) * InversePeriodBlockMatrix u = _ from hO, e7,
        mul_smul_comm, ev_smul_right, mul_assoc (InversePeriodBlockMatrix Ω), Pi.smul_apply, smul_eq_mul]
      exact mul_mul_mul_comm _ _ _ _
    · ring
  have e9 : chiP Ω p = c ^ e * chiP u p' := by simp [chiP, ← j0, Finset.prod_mul_distrib]
  have ht' : ‖t‖ * ‖A.det‖ = ‖c‖ ^ (2 * g + 2) := by
    rw [← norm_mul, ht, ← norm_pow]; congr 1; ring
  have c1 := norm_ne_zero_iff.2 c0
  rw [HodgeLocusAuxFunction, HodgeLocusAuxFunction, e8, eval_smul hP, norm_mul, norm_pow, mul_comm (_ ^ κ), mul_assoc, ← mul_pow]
  congr 2
  rw [e9, rho, rho, hsup, act_det hβ h, mul_pow ‖c‖, pow_add ‖c‖, pow_add ‖c‖, pow_mul, ← ht',
    div_mul_eq_div_div, div_eq_mul_inv _ (sup u ^ _), div_eq_mul_inv _ (sup u ^ _)]
  have := mul_ne_zero_iff.1 (ht' ▸ pow_ne_zero (2 * g + 2) c1)
  have := this.1
  have := norm_ne_zero_iff.2 A0
  generalize (sup u ^ _)⁻¹ = z
  simp only [norm_mul, norm_pow, mul_pow]
  field_simp
theorem holomorphic_vec_and_chi (p : Ix3 g d e → FactorCharacteristic g) (s i) :
    HolS (fun Ω => vec Ω p w s i) ∧ HolS fun Ω => chiP Ω p := by
  have j0 := fun q : FactorCharacteristic g => holomorphic_thetaJet q [] (by simp)
  have j1 := fun (q : FactorCharacteristic g) i => holomorphic_thetaJet q [i] (by simp)
  have D : ∀ i j, HolS (ScaledThetaMatrixD · (p ∘ .inl) i j) := fun i j => hs (hm (j0 _) (j1 _ _)) (hm (j0 _) (j1 _ _))
  have Q : ∀ i j, HolS (ScaledThetaMatrixQ · (p ∘ .inl) i j) := fun i j =>
    hs (hm (j0 _) (holomorphic_thetaJet _ [i, j] le_rfl)) (hm (j1 _ _) (j1 _ _))
  have a : ∀ i j, HolS fun Ω => (ScaledThetaMatrixD Ω (p ∘ .inl)).adjugate i j := fun i j => by
    simp only [adjugate_apply]
    refine hD fun k l => ?_
    simp only [updateRow_apply]
    split_ifs
    exacts [hc _, D _ _]
  have n := hp (hm (hp (j0 (p (.inl none))) 2) (hD D)) (Fintype.card J)
  refine ⟨?_, hP _ fun a => j0 _⟩
  rcases i with _ | _ | i
  · exact hm (j0 _) n
  · have O : ∀ i j, HolS fun Ω : Mat ℂ g => InversePeriodBlockMatrix Ω i j := fun i j => by
      unfold InversePeriodBlockMatrix
      refine hB ?_ ?_ ?_ (fun i j => ?_) i j
      exacts [fun _ _ => hc _, fun _ _ => hc _, fun _ _ => hc _,
        hm (G := (· i j)) (hc _) fun _ _ _ _ _ t => t i j]
    have B : ∀ i j, HolS fun Ω : Mat ℂ g => ScaledInverseBlockMatrix Ω (p ∘ .inl) i j := fun i j => by
      unfold ScaledInverseBlockMatrix
      refine hB (fun i j => ?_) ?_ (fun i j => ?_) (fun i j => ?_) i j
      exacts [hm (hp (j0 _) 4) (a i j), fun _ _ => hc _,
        hm (hp (j0 _) 2) (hS fun l => hm (Q i l) (a l j)), hm (hD D) (D j i)]
    exact hm (j0 _) (hS fun i => hm (hc _) (hP _ fun t => hS fun j => hm (O _ j) (B j _)))
  · exact hm (j0 _) n
theorem nf_inv (h : Sieg Ω) (y : Option (Fin g) → Fin (g + g) → ℝ) :
    (Serve (fun j => hth Ω (y j)) ↔ dn Ω (fun j => (1, y j)) ≠ 0) ∧
    (dn Ω (fun j => (1, y j)) ≠ 0 → (nf (O₀ Ω) fun j => hth Ω (y j))⁻¹
      = (dn Ω fun j => (1, y j))⁻¹ • (InversePeriodBlockMatrix Ω * ScaledInverseBlockMatrix Ω fun j => (1, y j))) := by
  have f0 : jt Ω (1, y none) [] = hth Ω (y none) 0 := one_mul _
  have D : ThetaFrameMatrixD (fun j => hth Ω (y j)) = (hth Ω (y none) 0 ^ 2)⁻¹ • ScaledThetaMatrixD Ω fun j => (1, y j) := by
    ext; simp [ThetaFrameMatrixD, ScaledThetaMatrixD, jt, div_eq_inv_mul]
  have Q : ThetaFrameMatrixQ (hth Ω (y none)) = (hth Ω (y none) 0 ^ 2)⁻¹ • ScaledThetaMatrixQ Ω fun j => (1, y j) := by
    ext; simp [ThetaFrameMatrixQ, ScaledThetaMatrixQ, jt, div_eq_inv_mul]
  have S : Serve (fun j => hth Ω (y j)) ↔ dn Ω (fun j => (1, y j)) ≠ 0 := by
    rw [Serve, D, det_smul, dn, f0]
    exact ⟨fun s => mul_ne_zero (pow_ne_zero _ s.2.1) (right_ne_zero_of_mul s.2.2), fun s =>
      ⟨fun j => fold_diff h _ [], (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul s), mul_ne_zero
        (pow_ne_zero _ (inv_ne_zero (left_ne_zero_of_mul s))) (right_ne_zero_of_mul s)⟩⟩
  refine ⟨S, fun n => inv_eq_right_inv ?_⟩
  obtain ⟨-, s, s'⟩ := S.2 n
  have E := congrArg transpose (mul_nonsing_inv _ (isUnit_iff_ne_zero.2 s'))
  rw [transpose_mul, transpose_one] at E
  rw [mul_smul_comm, inv_smul_eq_iff₀ n, nf, mul_assoc, ← mul_assoc (O₀ Ω), frame_mul_inverseFrame, one_mul, ScaledInverseBlockMatrix, blk_mul,
    ← blk_one, blk_smul, dn, f0]
  generalize (ThetaFrameMatrixD fun j => hth Ω (y j))⁻¹ᵀ = X at E ⊢
  rw [D, transpose_smul, mul_smul_comm, inv_smul_eq_iff₀ (pow_ne_zero 2 s)] at E
  simp only [D, Q, mul_zero, zero_mul, add_zero, zero_add, smul_zero, mul_smul_comm, smul_mul_assoc,
    neg_mul, mul_adjugate, E, smul_smul, mul_assoc, smul_neg]
  beta_reduce at s
  congr 1
  · congr 1; field_simp
  · rw [neg_add_eq_zero]; congr 1; field_simp
  · rw [mul_comm]

end MumfordTateTateForms.AH
