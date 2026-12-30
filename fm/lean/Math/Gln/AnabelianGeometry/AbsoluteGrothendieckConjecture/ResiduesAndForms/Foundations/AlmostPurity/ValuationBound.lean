import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.Statement

open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem wAbs_le_of_wAbs_zero_le {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (x : WittVector p L) (δ : ℝ) (h : wAbs v 0 x ≤ ENNReal.ofReal ((p : ℝ) ^ (-δ))) (n : ℕ) :
    wAbs v n x ≤ ENNReal.ofReal ((p : ℝ) ^ (-δ / (p : ℝ) ^ n)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  unfold wAbs at h ⊢
  refine iSup_le fun k => ?_
  have hk := (le_iSup (fun k : ℕ => ((((p : ℝ≥0) ^ k)⁻¹ * v (x.coeff k) ^
      ((p : ℝ) ^ (-((k : ℝ) + ((0 : ℕ) : ℝ) + 2))) : ℝ≥0) : ℝ≥0∞)) k).trans h
  have hy0 : (0 : ℝ) ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg hp0.le _
  have hy0' : (0 : ℝ) ≤ (p : ℝ) ^ (-δ / (p : ℝ) ^ n) := Real.rpow_nonneg hp0.le _
  rw [ENNReal.ofReal, ENNReal.coe_le_coe, Real.le_toNNReal_iff_coe_le hy0] at hk
  rw [ENNReal.ofReal, ENNReal.coe_le_coe, Real.le_toNNReal_iff_coe_le hy0']
  push_cast at hk ⊢
  set A : ℝ := (v (x.coeff k) : ℝ) with hA
  have hA0 : 0 ≤ A := NNReal.coe_nonneg _
  set B : ℝ := A ^ ((p : ℝ) ^ (-((k : ℝ) + 2))) with hB
  have hB0 : 0 ≤ B := Real.rpow_nonneg hA0 _
  have hk' : ((p : ℝ) ^ k)⁻¹ * B ≤ (p : ℝ) ^ (-δ) := by simpa [hB] using hk
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 k
  have hq0 : (0 : ℝ) < ((p : ℝ) ^ n)⁻¹ := inv_pos.2 (pow_pos hp0 n)
  have hq1 : ((p : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
  have hexp : (p : ℝ) ^ (-((k : ℝ) + n + 2)) = (p : ℝ) ^ (-((k : ℝ) + 2)) * ((p : ℝ) ^ n)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]
    congr 1; ring
  rw [hexp, Real.rpow_mul hA0]
  have hBle : B ≤ (p : ℝ) ^ ((k : ℝ) - δ) := by
    rw [Real.rpow_sub hp0, Real.rpow_natCast]
    have := (inv_mul_le_iff₀ hpk).1 hk'
    rw [Real.rpow_neg hp0.le] at this
    rwa [div_eq_mul_inv]
  have hBq : B ^ ((p : ℝ) ^ n)⁻¹ ≤ ((p : ℝ) ^ ((k : ℝ) - δ)) ^ ((p : ℝ) ^ n)⁻¹ :=
    Real.rpow_le_rpow hB0 hBle hq0.le
  rw [← Real.rpow_mul hp0.le] at hBq
  calc ((p : ℝ) ^ k)⁻¹ * B ^ ((p : ℝ) ^ n)⁻¹
      ≤ ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ (((k : ℝ) - δ) * ((p : ℝ) ^ n)⁻¹) :=
        mul_le_mul_of_nonneg_left hBq (inv_nonneg.2 hpk.le)
    _ = (p : ℝ) ^ (-(k : ℝ) + ((k : ℝ) - δ) * ((p : ℝ) ^ n)⁻¹) := by
        rw [Real.rpow_add hp0, Real.rpow_neg hp0.le, Real.rpow_natCast]
    _ ≤ (p : ℝ) ^ (-δ / (p : ℝ) ^ n) := by
        apply Real.rpow_le_rpow_of_exponent_le hp1.le
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have : -(k : ℝ) + ((k : ℝ) - δ) * ((p : ℝ) ^ n)⁻¹ - (-δ / (p : ℝ) ^ n)
            = (k : ℝ) * (((p : ℝ) ^ n)⁻¹ - 1) := by rw [div_eq_mul_inv]; ring
        nlinarith

open scoped Classical in
theorem almostPurity_hypotheses_galoisField_four :
    Nontrivial (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) ∧
      FaithfulSMul (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) (GaloisField 2 2) ∧
      ∀ (g : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) (x : GaloisField 2 2),
        (1 : Valuation (GaloisField 2 2) ℝ≥0) (g • x) = (1 : Valuation (GaloisField 2 2) ℝ≥0) x := by
  refine ⟨?_, inferInstance, ?_⟩
  · have hcard : Nat.card (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) = 2 := by
      rw [IsGalois.card_aut_eq_finrank, GaloisField.finrank 2 (by norm_num)]
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [hcard]; norm_num
  · intro g x
    by_cases hx : x = 0
    · subst hx; simp
    · have hgx : g • x ≠ 0 := by
        intro h0; apply hx
        have : g • x = g • (0 : GaloisField 2 2) := by rw [h0, smul_zero]
        exact smul_left_cancel g this
      rw [Valuation.one_apply_of_ne_zero hgx, Valuation.one_apply_of_ne_zero hx]

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
