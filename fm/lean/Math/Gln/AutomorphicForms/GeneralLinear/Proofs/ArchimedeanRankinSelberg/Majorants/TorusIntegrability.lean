import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusMajorantIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open Set

theorem gy (d : ℕ) (hd : 1 ≤ d) (e y : ℝ) (hy : 0 < y) : y ^ (d - 1) * (y ^ d) ^ (e - 1) = y ^ ((d : ℝ) * e - 1) := by
  rw [← Real.rpow_natCast y (d - 1), ← Real.rpow_natCast y d, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
  congr 1
  rw [Nat.cast_sub hd]; push_cast; ring

theorem rad (d : ℕ) (hd : 1 ≤ d) (c e : ℝ) (N : ℕ) (hN : (d : ℝ) * c < N) (he0 : 0 < e) (hec : e ≤ c) :
    IntegrableOn (fun y : ℝ => y ^ (d - 1) • ((y ^ d) ^ (e - 1) * ((1 + y) ^ N)⁻¹)) (Ioi 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : Measurable fun y : ℝ => y ^ (d - 1) • ((y ^ d) ^ (e - 1) * ((1 + y) ^ N)⁻¹) := by
    refine (measurable_id.pow_const _).smul (((measurable_id.pow_const d).pow_const _).mul ?_)
    exact ((measurable_const.add measurable_id).pow_const N).inv
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) * e - 1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      nlinarith [mul_pos hd0 he0]
    refine Integrable.mono' h1 hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := hy.1
    rw [smul_eq_mul, ← mul_assoc, gy d hd e y hy0, Real.norm_of_nonneg (by positivity)]
    have : ((1 + y) ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    calc _ ≤ y ^ ((d : ℝ) * e - 1) * 1 := by gcongr
      _ = _ := mul_one _
  · have h1 : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) * e - 1 - N)) (Ioi 1) := by
      refine integrableOn_Ioi_rpow_of_lt ?_ zero_lt_one
      nlinarith [mul_le_mul_of_nonneg_left hec hd0.le]
    refine Integrable.mono' h1 hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := lt_trans zero_lt_one hy
    rw [smul_eq_mul, ← mul_assoc, gy d hd e y hy0, Real.norm_of_nonneg (by positivity), Real.rpow_sub hy0 _ (N : ℝ), Real.rpow_natCast, div_eq_mul_inv]
    have : ((1 + y) ^ N)⁻¹ ≤ (y ^ N)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hy0.le (by linarith) N)
    gcongr

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → St_tor := by
  intro _ 𝕜 _ _ _ μ hμ r c
  have hd : 1 ≤ dd 𝕜 := Module.finrank_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((dd 𝕜 : ℝ) * c)
  refine ⟨N, fun e he => ?_⟩
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  refine Integrable.fintype_prod (f := fun i (t : 𝕜) => md t ^ (e i - 1) * ((1 + ‖t‖) ^ N)⁻¹) fun i => ?_
  have := (MeasureTheory.integrable_fun_norm_addHaar μ (f := fun y : ℝ => (y ^ dd 𝕜) ^ (e i - 1) * ((1 + y) ^ N)⁻¹)).mpr (rad (dd 𝕜) hd c (e i) N hN (he i).1 (he i).2)
  exact this

end GeneralLinearForms.Proofs₂.TorusMajorantIntegrability
