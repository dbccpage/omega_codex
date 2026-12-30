import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.TwoBlockDomination
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.DeterminantNormBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationDoubleIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.TwoBlockProductFunctionalEquation

theorem r1 {m : ℝ} (hm : 0 < m) (q : ℕ) (t : ℝ) (ht : (q : ℝ) ≤ t) :
    (1 + m⁻¹) ^ q * m ^ t ≤ (1 + m) ^ (q + ⌈t - q⌉₊) := by
  have e : m ^ t = m ^ q * m ^ (t - q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hm]; congr 1; ring
  have e2 : (1 + m⁻¹) ^ q * m ^ q = (1 + m) ^ q := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have e3 : m ^ (t - q) ≤ (1 + m) ^ ⌈t - q⌉₊ :=
    calc m ^ (t - q) ≤ (1 + m) ^ (t - q) := Real.rpow_le_rpow hm.le (by linarith) (by linarith)
      _ ≤ (1 + m) ^ ((⌈t - q⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  rw [e, ← mul_assoc, e2, pow_add]
  gcongr

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

theorem one (n q : ℕ) (t : ℝ) (ht : (q : ℝ) ≤ t) : ∃ (K : ℝ) (A : ℕ), 0 ≤ K ∧ ∀ x : GL (Fin n) 𝕜,
    ((1 + ‖(fun a b => x.val a b : Mx n 𝕜)‖) * (1 + (md (dt x).val)⁻¹)) ^ q * md (dt x).val ^ t ≤
      K * (1 + ‖(fun a b => x.val a b : Mx n 𝕜)‖) ^ A := by
  set M := q + ⌈t - q⌉₊
  set K0 : ℝ := (n ! : ℝ) ^ dd 𝕜
  refine ⟨(2 * K0) ^ M, q + n * dd 𝕜 * M, by positivity, fun x => ?_⟩
  have hmP : md (dt x).val ≤ K0 * (1 + ‖(fun a b => x.val a b : Mx n 𝕜)‖) ^ (n * dd 𝕜) :=
    GeneralLinearForms.Proofs₂.HaarGroupIntegrability.md_det_le_factorial_pow_mul_P_pow (fun a b => x.val a b)
  have hm0 : 0 < md (dt x).val := pow_pos (norm_pos_iff.2 (dt x).ne_zero) _
  generalize md (dt x).val = m at *
  have hp1 : 1 ≤ 1 + ‖(fun a b => x.val a b : Mx n 𝕜)‖ := by simp
  generalize 1 + ‖(fun a b => x.val a b : Mx n 𝕜)‖ = p at *
  have hK : 1 ≤ K0 := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n))
  have h1 : 1 + m ≤ 2 * K0 * p ^ (n * dd 𝕜) := by
    have : 1 ≤ K0 * p ^ (n * dd 𝕜) := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hp1)
    linarith
  have hp0 : 0 ≤ p := by linarith
  calc (p * (1 + m⁻¹)) ^ q * m ^ t = p ^ q * ((1 + m⁻¹) ^ q * m ^ t) := by rw [mul_pow]; ring
    _ ≤ p ^ q * (1 + m) ^ M := by gcongr; exact r1 hm0 q t ht
    _ ≤ p ^ q * (2 * K0 * p ^ (n * dd 𝕜)) ^ M := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring

theorem entryBound_inv₂ {n : ℕ} {C : ℝ} {x : GL (Fin n) 𝕜} (h : HasEntriesBoundedBy C x) : HasEntriesBoundedBy C x⁻¹ := fun a b => ⟨(h a b).2, (h a b).1⟩

theorem entryBound_of_le {n : ℕ} {C C' : ℝ} (hC : C ≤ C') {x : GL (Fin n) 𝕜} (h : HasEntriesBoundedBy C x) : HasEntriesBoundedBy C' x :=
  fun a b => ⟨(h a b).1.trans hC, (h a b).2.trans hC⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem fin (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ)
    (hG : Measurable fun q : GL (Fin i) 𝕜 × GL (Fin l) 𝕜 => G q.1 q.2) (K : ℝ)
    (h : ∀ m₁ m₂, ‖G m₁ m₂‖ / (md (dt m₁).val ^ i * md (dt m₂).val ^ l) ≤
      K * (1 + ‖((fun a b => m₁.val a b : Mx i 𝕜), (fun a b => m₂.val a b : Mx l 𝕜))‖) ^
        (-((Module.finrank ℝ (Mx i 𝕜 × Mx l 𝕜) + 1 : ℕ) : ℝ))) (hK : 0 ≤ K) : IntegrableOnGLProduct μ G := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  have := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar (n := i) μ
  have := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar (n := l) μ
  have := sfM μ i i
  have := sfM μ l l
  have wi : Integrable (fun p : Mx i 𝕜 × Mx l 𝕜 => (1 + ‖p‖) ^
      (-((Module.finrank ℝ (Mx i 𝕜 × Mx l 𝕜) + 1 : ℕ) : ℝ))) ((muM μ i i).prod (muM μ l l)) :=
    integrable_one_add_norm (by push_cast; linarith)
  have hd : Measurable fun p : Mx i 𝕜 × Mx l 𝕜 => ((md (of p.1).det ^ i * md (of p.2).det ^ l : ℝ) : ℂ) := by
    have h2 : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop
    have d1 : Continuous fun M : Mx i 𝕜 => (of M).det := Continuous.matrix_det continuous_id
    have d2 : Continuous fun M : Mx l 𝕜 => (of M).det := Continuous.matrix_det continuous_id
    exact (Complex.continuous_ofReal.comp ((((h2.comp d1).comp continuous_fst).pow i).mul (((h2.comp d2).comp continuous_snd).pow l))).measurable
  refine Integrable.mono' (wi.const_mul K) ((E2_meas G hG).div hd).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  show ‖E2 G p / _‖ ≤ K * _
  have hr : 0 ≤ K * (1 + ‖p‖) ^ (-((Module.finrank ℝ (Mx i 𝕜 × Mx l 𝕜) + 1 : ℕ) : ℝ)) :=
    mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  by_cases h1 : IsUnit (of p.1)
  · by_cases h2 : IsUnit (of p.2)
    · have hnn : 0 ≤ md (of p.1).det ^ i * md (of p.2).det ^ l := by unfold md; positivity
      rw [E2_of_isUnit G p h1 h2, norm_div, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact h h1.unit h2.unit
    · rw [E2_n2 G p h2]; simpa using hr
  · rw [E2_n1 G p h1]; simpa using hr

end GeneralLinearForms.Proofs₂.FunctionalEquationDoubleIntegrability
