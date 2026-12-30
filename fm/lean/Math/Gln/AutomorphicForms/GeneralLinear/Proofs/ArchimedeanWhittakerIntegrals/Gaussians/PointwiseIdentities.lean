import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianZetaIntegral
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

lemma base (a : ℂ) (ha : 0 < a.re) (c : ℝ) (hc : 0 < c) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-(c * t)) = (c : ℂ) ^ (-a) * Gamma a := by
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hc, one_div, inv_cpow_ofReal_nonneg hc.le, cpow_neg]

lemma integral_cpow_mul_exp_div_eq_gammaComplex (a : ℂ) (ha : 0 < a.re) :
    ∫ r : ℝ in Ioi 0, ((r : ℂ) ^ a * (Real.exp (-Real.pi * 2 * r) : ℝ)) / r = Gammaℂ a / 2 := by
  have h := base a ha (2 * Real.pi) (by positivity)
  rw [Gammaℂ_def]
  have e : (2 * (2 * (Real.pi : ℂ)) ^ (-a) * Gamma a) / 2 = ((2 * Real.pi : ℝ) : ℂ) ^ (-a) * Gamma a := by
    push_cast; ring
  rw [e, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hr)
  rw [cpow_sub _ _ hr0, cpow_one, ofReal_exp]
  have : ((-Real.pi * 2 * r : ℝ) : ℂ) = -(((2 * Real.pi : ℝ) : ℂ) * r) := by push_cast; ring
  rw [this]
  ring

lemma integral_cpow_mul_gaussian_div_eq_gammaReal (a : ℂ) (ha : 0 < a.re) :
    ∫ r : ℝ in Ioi 0, ((r : ℂ) ^ a * (Real.exp (-Real.pi * 1 * r ^ 2) : ℝ)) / r = Gammaℝ a / 2 := by
  have h := base (a / 2) (by simpa using ha) Real.pi Real.pi_pos
  have m := mellin_comp_rpow (fun t : ℝ => cexp (-(Real.pi * t))) a 2
  simp only [mellin, smul_eq_mul] at m
  rw [Gammaℝ_def, neg_div]
  have h' : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a / ((2 : ℝ) : ℂ) - 1) * cexp (-(Real.pi * t)) = (Real.pi : ℂ) ^ (-(a / 2)) * Gamma (a / 2) := by
    rw [← h]; norm_num
  rw [h'] at m
  have e : (Real.pi : ℂ) ^ (-(a / 2)) * Gamma (a / 2) / 2 = |(2 : ℝ)|⁻¹ • ((Real.pi : ℂ) ^ (-(a / 2)) * Gamma (a / 2)) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul]; push_cast; ring
  rw [e, ← m]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hr)
  rw [cpow_sub _ _ hr0, cpow_one, ofReal_exp]
  have : ((-Real.pi * 1 * r ^ 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * ((r ^ (2 : ℝ) : ℝ) : ℂ)) := by
    rw [Real.rpow_two]; push_cast; ring
  rw [this]
  ring

lemma ite_conj_pow_natAbs_mul_div_norm_zpow_eq_norm_pow (z : ℂ) (hz : z ≠ 0) (i : ℤ) :
    (if 0 ≤ i then conj z else z) ^ i.natAbs * (z / ‖z‖) ^ i = (‖z‖ : ℂ) ^ i.natAbs := by
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  by_cases hi : 0 ≤ i
  · rw [if_pos hi]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [Int.natAbs_natCast, zpow_natCast, ← mul_pow]
    congr 1
    rw [mul_div_assoc', mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  · rw [if_neg hi]
    obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -i)
    have : i = -(n : ℤ) := by omega
    subst this
    rw [Int.natAbs_neg, Int.natAbs_natCast, _root_.zpow_neg, zpow_natCast, div_pow]
    field_simp

lemma real_pow_emod_two_mul_div_norm_zpow_eq_norm_pow (z : ℂ) (hz : z ≠ 0) (him : z.im = 0) (i : ℤ) :
    (if 0 ≤ i then conj z else z) ^ (i % 2).toNat * (z / ‖z‖) ^ i = (‖z‖ : ℂ) ^ (i % 2).toNat := by
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have hc : conj z = z := Complex.conj_eq_iff_im.2 him
  rw [hc, ite_self]
  set u := z / ‖z‖ with hu
  have hu0 : u ≠ 0 := div_ne_zero hz hn
  have hu2 : u ^ 2 = 1 := by
    have : z * z = (‖z‖ : ℂ) ^ 2 := by
      nth_rewrite 2 [← hc]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hu, div_pow, sq z, this, div_self (pow_ne_zero _ hn)]
  have hzu : z = ‖z‖ * u := by rw [hu]; field_simp
  have hw : (((i % 2).toNat : ℕ) : ℤ) = i % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have key : u ^ (i % 2).toNat * u ^ i = 1 := by
    rw [← zpow_natCast, hw, ← zpow_add₀ hu0]
    have : i % 2 + i = 2 * (i % 2 + i / 2) := by omega
    rw [this, _root_.zpow_mul, zpow_ofNat, hu2, _root_.one_zpow]
  calc z ^ (i % 2).toNat * u ^ i = (‖z‖ * u) ^ (i % 2).toNat * u ^ i := by rw [← hzu]
    _ = (‖z‖ : ℂ) ^ (i % 2).toNat * (u ^ (i % 2).toNat * u ^ i) := by rw [mul_pow]; ring
    _ = _ := by rw [key, mul_one]

lemma expl (m : ℝ) (hm : 0 < m) (s : ℂ) : cexp (s * (Real.log m : ℝ)) = (m : ℂ) ^ s := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hm.ne'), Complex.ofReal_log hm.le, mul_comm]

lemma ptR (z : ℂ) (hz : z ≠ 0) (him : z.im = 0) (i : ℤ) (s G : ℂ) :
    (if 0 ≤ i then conj z else z) ^ (i % 2).toNat * G * ((z / ‖z‖) ^ i * cexp (s * (Real.log ‖z‖ : ℝ))) =
      (‖z‖ : ℂ) ^ (s + ((i % 2).toNat : ℕ)) * G := by
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [expl _ hp, cpow_add _ _ (ofReal_ne_zero.2 hp.ne'), cpow_natCast, ← real_pow_emod_two_mul_div_norm_zpow_eq_norm_pow z hz him i]
  ring

lemma ptC (z : ℂ) (hz : z ≠ 0) (i : ℤ) (s G : ℂ) :
    (if 0 ≤ i then conj z else z) ^ i.natAbs * G * ((z / ‖z‖) ^ i * cexp (s * (Real.log (‖z‖ ^ 2) : ℝ))) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s + (i.natAbs : ℂ) / 2) * G := by
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hp2 : 0 < ‖z‖ ^ 2 := by positivity
  have e : ((‖z‖ ^ 2 : ℝ) : ℂ) ^ ((i.natAbs : ℂ) / 2) = (‖z‖ : ℂ) ^ i.natAbs := by
    have : ((i.natAbs : ℂ) / 2) = (((i.natAbs : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← ofReal_cpow hp2.le, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hp.le]
    have : ((2 : ℕ) : ℝ) * ((i.natAbs : ℝ) / 2) = (i.natAbs : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]; push_cast; rfl
  rw [expl _ hp2, cpow_add _ _ (ofReal_ne_zero.2 hp2.ne'), e, ← ite_conj_pow_natAbs_mul_div_norm_zpow_eq_norm_pow z hz i]
  ring

end GeneralLinearForms.Proofs₂.GaussianZetaIntegral
