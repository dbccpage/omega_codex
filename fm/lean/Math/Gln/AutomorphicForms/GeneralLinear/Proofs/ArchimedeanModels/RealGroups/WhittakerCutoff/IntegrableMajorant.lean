import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ConvolvedWhittakerFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜]

lemma dpos : 0 < dd 𝕜 := Module.finrank_pos

lemma exists_bound_kernel_mul_modulus_rpow {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (e : ℝ) (M K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : 𝕜ˣ,
    ‖k t‖ * md t.val ^ e * (max ‖t.val‖ ‖t.val‖⁻¹) ^ M * (1 + ‖t.val‖) ^ K ≤ C := by
  obtain ⟨C1, h1⟩ := hk.2 (-e + M)
  obtain ⟨C2, h2⟩ := hk.2 (-e - (M + K : ℕ))
  refine ⟨2 ^ K * (|C1| + |C2|), by positivity, fun t => ?_⟩
  have hr : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  set r := ‖t.val‖ with hrd
  have hm : 0 < md t.val := by unfold md; positivity
  have hmr : md t.val = r ^ dd 𝕜 := rfl
  set m := md t.val with hmd
  have hme : 0 < m ^ e := Real.rpow_pos_of_pos hm e
  rcases le_total r 1 with h | h
  · have key : ‖k t‖ * m ^ e ≤ |C1| * m ^ M := by
      calc ‖k t‖ * m ^ e ≤ (C1 * m ^ (-e + M)) * m ^ e := by gcongr; exact h1 t
        _ = C1 * m ^ ((M : ℕ) : ℝ) := by rw [mul_assoc, ← Real.rpow_add hm]; congr 2; ring
        _ = C1 * m ^ M := by rw [Real.rpow_natCast]
        _ ≤ |C1| * m ^ M := by gcongr; exact le_abs_self _
    have hmx : max r r⁻¹ = r⁻¹ := max_eq_right (h.trans ((one_le_inv₀ hr).2 h))
    have hml : m ≤ r := by rw [hmr]; exact pow_le_of_le_one hr.le h dpos.ne'
    rw [hmx]
    calc ‖k t‖ * m ^ e * r⁻¹ ^ M * (1 + r) ^ K ≤ |C1| * r ^ M * r⁻¹ ^ M * 2 ^ K := by
          have k2 : ‖k t‖ * m ^ e ≤ |C1| * r ^ M := key.trans (by gcongr)
          have k3 : (1 + r) ^ K ≤ 2 ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
          have k4 : ‖k t‖ * m ^ e * r⁻¹ ^ M ≤ |C1| * r ^ M * r⁻¹ ^ M := mul_le_mul_of_nonneg_right k2 (by positivity)
          exact mul_le_mul k4 k3 (by positivity) (by positivity)
      _ = 2 ^ K * |C1| := by rw [mul_assoc |C1|, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]; ring
      _ ≤ _ := by gcongr; linarith [abs_nonneg C2]
  · have key : ‖k t‖ * m ^ e * m ^ (M + K) ≤ |C2| := by
      calc ‖k t‖ * m ^ e * m ^ (M + K) ≤ (C2 * m ^ (-e - (M + K : ℕ))) * m ^ e * m ^ (M + K) := by gcongr; exact h2 t
        _ = C2 * m ^ (0 : ℝ) := by
          rw [← Real.rpow_natCast m (M + K), mul_assoc, mul_assoc, ← Real.rpow_add hm, ← Real.rpow_add hm]; congr 2; ring
        _ ≤ |C2| := by rw [Real.rpow_zero, mul_one]; exact le_abs_self _
    have hmx : max r r⁻¹ = r := max_eq_left ((inv_le_one_of_one_le₀ h).trans h)
    have hml : r ≤ m := by rw [hmr]; exact le_self_pow₀ h dpos.ne'
    rw [hmx]
    calc ‖k t‖ * m ^ e * r ^ M * (1 + r) ^ K ≤ ‖k t‖ * m ^ e * r ^ M * (2 * r) ^ K := by gcongr; linarith
      _ = 2 ^ K * (‖k t‖ * m ^ e * r ^ (M + K)) := by rw [mul_pow, pow_add]; ring
      _ ≤ 2 ^ K * (‖k t‖ * m ^ e * m ^ (M + K)) := by gcongr
      _ ≤ 2 ^ K * |C2| := by gcongr
      _ ≤ _ := by gcongr; linarith [abs_nonneg C1]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

lemma measurable_uk {k : 𝕜ˣ → ℂ} (hk : Continuous k) : Measurable (uk k) := by
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have e : ({0}ᶜ : Set 𝕜).domRestrict (uk k) = fun t => k (Units.mk0 t.1 t.2) := by
    funext t
    have : t.1 ≠ 0 := t.2
    simp [uk, Set.domRestrict, this]
  rw [e]
  refine hk.comp (Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩)
  exact (continuous_subtype_val.inv₀ fun t => t.2 : Continuous fun t : ({0}ᶜ : Set 𝕜) => (t.1)⁻¹)

lemma measurable_toGeneralLinear : Measurable (GeneralLinearForms.Proofs₂.L_j35.uf : Mx n 𝕜 → GL (Fin n) 𝕜) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have e : (GeneralLinearForms.Proofs₂.L_j35.uf : Mx n 𝕜 → GL (Fin n) 𝕜) = {y : Mx n 𝕜 | IsUnit (of y)}.piecewise GeneralLinearForms.Proofs₂.L_j35.uf (fun _ => 1) := by
    funext y
    by_cases h : IsUnit (of y)
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, GeneralLinearForms.Proofs₂.L_j35.uf]
  rw [e]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const GeneralLinearForms.Proofs₂.L_j35.unit_open.measurableSet
  intro y hy
  exact (GeneralLinearForms.Proofs₂.L_j35.continuousAt_toUnit y hy).continuousWithinAt

lemma measurable_extendByZero {κ : GL (Fin n) 𝕜 → ℂ} (hκ : Measurable κ) : Measurable (ex0 κ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have e : ex0 κ = {y : Mx n 𝕜 | IsUnit (of y)}.piecewise (fun y => κ (GeneralLinearForms.Proofs₂.L_j35.uf y)) 0 := by
    funext y
    unfold ex0 GeneralLinearForms.Proofs₂.L_j35.uf
    by_cases h : IsUnit (of y)
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h]
  rw [e]
  exact (hκ.comp measurable_toGeneralLinear).piecewise GeneralLinearForms.Proofs₂.L_j35.unit_open.measurableSet measurable_const

lemma phi_int (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (j : ℕ) :
    Integrable (fun q : 𝕜 × (Fin j → 𝕜) => ((1 + ‖q.1‖) ^ (dd 𝕜 + 1))⁻¹ * ((1 + ‖q.2‖) ^ (j * dd 𝕜 + 1))⁻¹) (μ.prod (Measure.pi fun _ => μ)) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : SigmaFinite μ := inferInstance
  have h1 : Integrable (fun t : 𝕜 => ((1 + ‖t‖) ^ (dd 𝕜 + 1))⁻¹) μ := by
    have h := integrable_one_add_norm (E := 𝕜) (μ := μ) (r := ((dd 𝕜 + 1 : ℕ) : ℝ)) (by
      have : Module.finrank ℝ 𝕜 = dd 𝕜 := rfl
      rw [this]; push_cast; linarith)
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only []
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h2 : Integrable (fun y : Fin j → 𝕜 => ((1 + ‖y‖) ^ (j * dd 𝕜 + 1))⁻¹) (Measure.pi fun _ => μ) := by
    have h := integrable_one_add_norm (E := Fin j → 𝕜) (μ := Measure.pi fun _ => μ) (r := ((j * dd 𝕜 + 1 : ℕ) : ℝ)) (by
      have : Module.finrank ℝ (Fin j → 𝕜) = j * dd 𝕜 := by
        rw [Module.finrank_pi_fintype]; simp [dd]
      rw [this]; push_cast; linarith)
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only []
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact h1.mul_prod h2

end GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
