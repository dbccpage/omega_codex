import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.RestrictionNorm
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.DerivativeEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.RankTwo.UnipotentCurve

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoWhittakerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃ GeneralLinearForms.Proofs₂.TorusTranslation

theorem mdR (t : ℝ) : md t = ‖t‖ := by unfold md; rw [GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula.dd1, pow_one]

theorem uk1 {n : ℕ} : IsUnitaryGL (1 : GL (Fin n) ℝ) := by unfold IsUnitaryGL; simp

theorem bn1 {n : ℕ} : HasEntriesBoundedBy 1 (1 : GL (Fin n) ℝ) := by
  intro a b
  have h : ‖(1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  exact ⟨h, h⟩

theorem B0 {n K : ℕ} {f : GL (Fin n) ℝ → ℂ} {B : ℝ} (hB : PBk K f B) : 0 ≤ B := (norm_nonneg _).trans (hB [] (by simp) 1 uk1)

theorem le_mul_rpow_of_small (T w J c B s1 a η : ℝ) (k : ℕ) (i : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hc : 0 ≤ c) (hB : 0 ≤ B) (hi : 0 ≤ i) (ha : s1 + 1 / 2 + (k - η) = k + a + i)
    (e : (2 * Real.pi * T) ^ k * w = T ^ s1 * T ^ (1 / 2 : ℝ) * J) (hJ : J ≤ c * B * T ^ ((k : ℝ) - η)) : w ≤ c * B * T ^ a := by
  have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ k := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hp : 0 < (2 * Real.pi * T) ^ k := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  rw [e]
  have e1 : T ^ s1 * T ^ (1 / 2 : ℝ) * T ^ ((k : ℝ) - η) = T ^ k * T ^ a * T ^ i := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT, ha, Real.rpow_add hT, Real.rpow_add hT, Real.rpow_natCast]
  have h3 : T ^ i ≤ 1 := Real.rpow_le_one hT.le hT1 hi
  have hTa : 0 < T ^ a := Real.rpow_pos_of_pos hT _
  calc T ^ s1 * T ^ (1 / 2 : ℝ) * J ≤ T ^ s1 * T ^ (1 / 2 : ℝ) * (c * B * T ^ ((k : ℝ) - η)) := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = c * B * (T ^ k * T ^ a * T ^ i) := by rw [← e1]; ring
    _ ≤ c * B * (T ^ k * T ^ a * 1) := by gcongr
    _ = 1 * (T ^ k * (c * B * T ^ a)) := by ring
    _ ≤ (2 * Real.pi) ^ k * (T ^ k * (c * B * T ^ a)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem small (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (ft0 : ArchimedeanRankinSelberg.FourierBoundOfInversionForm) (t2s : ArchimedeanRankinSelberg.OneBlockSectionInversionForm) (t2w : ArchimedeanRankinSelberg.OneBlockWhittakerFourierIntegral) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (x : ℤ × ℂ) (η : ℝ) (hη : 0 < η) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := 2) (pr x), ∀ B, PBk K f B → ∀ (o : GL (Fin 2) ℝ) (τ : ℝˣ), IsUnitaryGL o → ‖τ.val‖ ≤ 1 →
      ‖Wf μ 1 (pr x) f (dg ![τ, 1] * o)‖ ≤ C * B * ‖τ.val‖ ^ (x.2.re - η + 1 / 2) := by
  have hk : 0 < max x.1.natAbs 1 := lt_max_of_lt_right one_pos
  obtain ⟨C1, h1⟩ := ft0 (max x.1.natAbs 1) η hk hη
  obtain ⟨K, A0, h2⟩ := t2s x
  refine ⟨K, |C1| * |A0|, by positivity, fun f hf B hB o τ ho hτ => ?_⟩
  obtain ⟨h, c1, c2, c3, c4⟩ := h2 f hf B hB o ho
  obtain ⟨i1, i2⟩ := h1 _ h (A0 * B) c1 c2 c3 c4
  have e := congrArg norm (t2w μ hμ x f hf o τ ho i1)
  have b := i2 τ.val (by rwa [← Real.norm_eq_abs])
  have hT : 0 < ‖τ.val‖ := norm_pos_iff.mpr τ.ne_zero
  have n1 : ‖(2 * (Real.pi : ℂ) * I * (τ.val : ℂ))‖ = 2 * Real.pi * ‖τ.val‖ := by simp [abs_of_pos Real.pi_pos]
  have n2 : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
  rw [norm_mul, norm_pow, n1, norm_mul, norm_mul, (((hch ℝ).2.2.2.1 _).2.2 τ 1).2.2.2.2.1, norm_modulusPow_of_pos _ (modulus_pos_of_nonzero τ.ne_zero), mdR, n2] at e
  refine le_mul_rpow_of_small _ _ _ _ B _ _ η _ ((x.1.natAbs : ℝ) / 2) hT hτ (by positivity) (B0 hB) (by positivity) ?_ e ?_
  · simp; ring
  · rw [← Real.norm_eq_abs] at b
    refine b.trans ?_
    have : C1 * (A0 * B) ≤ |C1| * |A0| * B := by
      rw [← mul_assoc, ← abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (B0 hB)
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hT.le _)

end GeneralLinearForms.Proofs₂.RankTwoWhittakerBound
