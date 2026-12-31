import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.PowerAnnihilation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.BoundedMatrixPowers

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.Claim Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_pow_p_pow_sub_one_eq_mul_one_add_atEveryPrime (hp3 : 2 ≤ p) {J : Type} [Nonempty J] (Y1 : nullColMatrix ℂ_[p] J)
    (hY1 : ‖Y1 - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹) : ∀ k : ℕ, ∃ E : nullColMatrix ℂ_[p] J, ‖E‖ ≤ (p : ℝ)⁻¹ ∧
      Y1 ^ (p ^ k) - 1 = ((p : nullColMatrix ℂ_[p] J)) ^ k * (Y1 - 1) * (1 + E) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  intro k
  induction k with
  | zero => exact ⟨0, by rw [norm_zero]; positivity, by simp⟩
  | succ k ih =>
    obtain ⟨E, hE, hk⟩ := ih
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y1 ^ (p ^ k) - 1 := ⟨_, rfl⟩
    have hZk : Z = ((p : nullColMatrix ℂ_[p] J)) ^ k * (Y1 - 1) * (1 + E) := by rw [hZ, hk]
    have hpk : ‖((p : nullColMatrix ℂ_[p] J)) ^ k‖ ≤ 1 := by
      rw [← Nat.cast_pow]
      exact (norm_natCast_nullColMatrix_le _).trans (IsUltrametricDist.norm_natCast_le_one _ _)
    have h1E : ‖(1 : nullColMatrix ℂ_[p] J) + E‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_of_eq norm_one) ?_)
      exact hE.trans (inv_le_one_of_one_le₀ hp1.le)
    have hZn : ‖Z‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [hZk]
      calc ‖((p : nullColMatrix ℂ_[p] J)) ^ k * (Y1 - 1) * (1 + E)‖
          ≤ ‖((p : nullColMatrix ℂ_[p] J)) ^ k‖ * ‖Y1 - 1‖ * ‖(1 : nullColMatrix ℂ_[p] J) + E‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ((p : ℝ) ^ 2)⁻¹ * 1 := by gcongr
        _ = _ := by ring
    obtain ⟨e, he, hstep⟩ := exists_add_one_pow_sub_one_eq_mul_one_add_atEveryPrime hp3 Z hZn
    refine ⟨E + e + E * e, ?_, ?_⟩
    · have hEe : ‖E * e‖ ≤ (p : ℝ)⁻¹ :=
        (norm_mul_le _ _).trans ((mul_le_mul hE he (norm_nonneg _) (by positivity)).trans
          (by
            have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
            nlinarith [inv_pos.mpr (show (0:ℝ) < p by linarith)]))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hEe)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hE he)
    · have hY : Y1 ^ (p ^ (k + 1)) = (Z + 1) ^ p := by
        rw [hZ, sub_add_cancel, ← pow_mul, pow_succ]
      have hc : ∀ x : nullColMatrix ℂ_[p] J, (p : nullColMatrix ℂ_[p] J) * x = x * (p : nullColMatrix ℂ_[p] J) :=
        fun x => Nat.cast_commute p x
      rw [hY, hstep]
      set q : nullColMatrix ℂ_[p] J := (p : nullColMatrix ℂ_[p] J) with hq
      set X : nullColMatrix ℂ_[p] J := (Y1 - 1) * ((1 + E) * (1 + e)) with hX
      calc q * Z * (1 + e) = Z * (1 + e) * q := by
            rw [hc Z, mul_assoc Z q, hc (1 + e), ← mul_assoc]
        _ = q ^ k * X * q := by rw [hZk, hX]; noncomm_ring
        _ = q ^ k * q * X := by rw [mul_assoc (q ^ k) X q, ← hc X, ← mul_assoc]
        _ = q ^ (k + 1) * (Y1 - 1) * (1 + (E + e + E * e)) := by rw [pow_succ, hX]; noncomm_ring

theorem frameCombination_matrixPadicPow_sub_one_eq_zero_atEveryPrime (hp3 : 2 ≤ p) {I J : Type} [Nonempty J] (g : J → I → ℂ_[p])
    (hg1 : ∀ j i, ‖g j i‖ ≤ 1) (Y1 Λ : nullColMatrix ℂ_[p] J) (hY2 : ‖Y1 - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹)
    (hΛt : Tendsto (fun a : ℤ_[p] => ‖nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ *
        (matrixPadicPow p Y1 a - 1) - Λ‖) (𝓝[≠] 0) (𝓝 0))
    (hΛ0 : ∀ j i, frameCombinationAddHom g hg1 j i Λ = 0) :
    ∀ (a : ℤ_[p]) j i, frameCombinationAddHom g hg1 j i (matrixPadicPow p Y1 a - 1) = 0 := by
  have hY1 := hY2.trans AbsoluteGrothendieck.Q2.inv_prime_sq_le_inv_prime
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpi0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hpi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hseq : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [PadicInt.norm_p]; exact hpi1)
    · exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hMk := hΛt.comp hseq
  obtain ⟨hPn, -, -, -, -⟩ := matrixPadicPowProps_holds J Y1 hY1
  have hMeq : ∀ k : ℕ, ∃ E : nullColMatrix ℂ_[p] J, ‖E‖ ≤ (p : ℝ)⁻¹ ∧
      nullColScalarMatrix (((((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) : ℂ_[p]))⁻¹ *
        (matrixPadicPow p Y1 ((p : ℤ_[p]) ^ k) - 1) = (Y1 - 1) * (1 + E) := by
    intro k
    obtain ⟨E, hE, hk⟩ := exists_pow_p_pow_sub_one_eq_mul_one_add_atEveryPrime hp3 Y1 hY2 k
    refine ⟨E, hE, ?_⟩
    have h1 : matrixPadicPow p Y1 ((p : ℤ_[p]) ^ k) = Y1 ^ (p ^ k) := by
      have := hPn (p ^ k); rw [Nat.cast_pow] at this; exact this
    have h2 : ((((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) = ((p ^ k : ℕ) : ℂ_[p]) := by
      show algebraMap ℚ_[p] ℂ_[p] ((((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p])) = _
      rw [PadicInt.coe_pow, PadicInt.coe_natCast, map_pow, map_natCast, Nat.cast_pow]
    have h3 : ((p ^ k : ℕ) : ℂ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [h1, hk, h2, ← Nat.cast_pow, nullColMatrix_natCast_eq_scalarMatrix, ← mul_assoc, ← mul_assoc,
      ← nullColScalarMatrix_mul, inv_mul_cancel₀ h3, nullColScalarMatrix_one, one_mul]
  have hA : ∀ j i, frameCombinationAddHom g hg1 j i (Y1 - 1) = 0 := by
    have hB : ∀ t : ℕ, ∀ j i, ‖frameCombinationAddHom g hg1 j i (Y1 - 1)‖ ≤ ((p : ℝ)⁻¹) ^ t := by
      intro t
      induction t with
      | zero =>
        intro j i
        rw [pow_zero]
        exact (frameCombinationAddHom_le g hg1 j i _).trans (hY1.trans hpi1.le)
      | succ t ih =>
        intro j i
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        obtain ⟨k, hk⟩ := (hMk.eventually (gt_mem_nhds hδ)).exists
        obtain ⟨E, hE, hEq⟩ := hMeq k
        have hk' : ‖(Y1 - 1) * (1 + E) - Λ‖ < δ := by rw [← hEq]; exact hk
        have hsplit : frameCombinationAddHom g hg1 j i ((Y1 - 1) * (1 + E)) =
            frameCombinationAddHom g hg1 j i (Y1 - 1) + frameCombinationAddHom g hg1 j i ((Y1 - 1) * E) := by
          rw [mul_add, mul_one, map_add]
        have hDE : ‖frameCombinationAddHom g hg1 j i ((Y1 - 1) * E)‖ ≤ ‖E‖ * ((p : ℝ)⁻¹) ^ t :=
          phi_mul_le g hg1 (Y1 - 1) E _ (by positivity) ih j i
        have hDE' : ‖frameCombinationAddHom g hg1 j i ((Y1 - 1) * E)‖ ≤ ((p : ℝ)⁻¹) ^ (t + 1) := by
          refine hDE.trans ?_
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right hE (by positivity)
        have hM : ‖frameCombinationAddHom g hg1 j i ((Y1 - 1) * (1 + E))‖ ≤ δ := by
          have e : frameCombinationAddHom g hg1 j i ((Y1 - 1) * (1 + E)) =
              frameCombinationAddHom g hg1 j i ((Y1 - 1) * (1 + E) - Λ) := by
            rw [map_sub, hΛ0, sub_zero]
          rw [e]
          exact (frameCombinationAddHom_le g hg1 j i _).trans hk'.le
        have e2 : frameCombinationAddHom g hg1 j i (Y1 - 1) = frameCombinationAddHom g hg1 j i ((Y1 - 1) * (1 + E)) -
            frameCombinationAddHom g hg1 j i ((Y1 - 1) * E) := by
          rw [hsplit]; ring
        rw [e2, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · have : 0 ≤ ((p : ℝ)⁻¹) ^ (t + 1) := by positivity
          linarith
        · rw [norm_neg]; linarith
    intro j i
    have hlim : Tendsto (fun t : ℕ => ((p : ℝ)⁻¹) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hpi0 hpi1
    have h0 : ‖frameCombinationAddHom g hg1 j i (Y1 - 1)‖ ≤ 0 :=
      ge_of_tendsto' hlim (fun t => hB t j i)
    exact norm_le_zero_iff.mp h0
  intro a j i
  have hD1 : ‖Y1 - 1‖ < 1 := lt_of_le_of_lt hY1 hpi1
  have hsum := summable_matrix_binomial_series Y1 hD1 a
  have hsumN : Summable (fun k : ℕ =>
      nullColScalarMatrix (((Ring.choose a (k + 1) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) * (Y1 - 1) ^ k) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hD1)
    refine (norm_mul_le _ _).trans ?_
    calc ‖(nullColScalarMatrix (((Ring.choose a (k + 1) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) : nullColMatrix ℂ_[p] J)‖ *
          ‖(Y1 - 1) ^ k‖ ≤ 1 * ‖Y1 - 1‖ ^ k := by
          gcongr
          · exact (norm_nullColScalarMatrix_le _).trans (norm_ringChoose_padicComplex_le_one a _)
          · exact norm_pow_le _ k
      _ = ‖Y1 - 1‖ ^ k := one_mul _
  have hmp : matrixPadicPow p Y1 a - 1 = (Y1 - 1) * ∑' k : ℕ,
      nullColScalarMatrix (((Ring.choose a (k + 1) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) * (Y1 - 1) ^ k := by
    unfold matrixPadicPow
    rw [hsum.tsum_eq_zero_add, ← hsumN.tsum_mul_left, Ring.choose_zero_right, pow_zero, mul_one]
    have e1 : ((((1 : ℤ_[p]) : ℚ_[p]) : ℂ_[p])) = 1 := by
      show algebraMap ℚ_[p] ℂ_[p] (((1 : ℤ_[p]) : ℚ_[p])) = 1
      rw [PadicInt.coe_one, map_one]
    rw [e1, nullColScalarMatrix_one, add_sub_cancel_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ', ← mul_assoc, ← nullColScalarMatrix_comm, mul_assoc]
  rw [hmp, frameCombinationAddHom_mul]
  simp [hA]

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
