import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerConvergence.ScaledIntegrand

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerDyadicConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem fin1 (w M P u e φ E : ℝ) (A : ℕ) (hw : 0 ≤ w) (hM : 0 ≤ M) (hP : 0 ≤ P) (he : 0 < e) (heu : e ≤ u) (hφ : 1 ≤ φ) (hE : E = 1) :
    w / (1 + u) ^ A * M * P ≤ ((1 + e) ^ A)⁻¹ * φ * w * M * P * E := by
  have h1 : ((1 + u) ^ A)⁻¹ ≤ ((1 + e) ^ A)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h2 : ((1 + u) ^ A)⁻¹ ≤ ((1 + e) ^ A)⁻¹ * φ := h1.trans (le_mul_of_one_le_right (by positivity) hφ)
  rw [hE, mul_one, div_eq_mul_inv]
  calc w * ((1 + u) ^ A)⁻¹ * M * P = ((1 + u) ^ A)⁻¹ * (w * M * P) := by ring
    _ ≤ ((1 + e) ^ A)⁻¹ * φ * (w * M * P) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_sc → DyadicLastRowWeightComparison := by
  intro _ _ 𝕜 _ _ _ μ hμ n ν hν W Φ x hn hx hW hz hΦ1 hΦ0 hG
  have := hν.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < dd 𝕜 := Module.finrank_pos
  obtain ⟨A, hA⟩ := exists_nat_gt (x * n * dd 𝕜)
  refine ⟨A, ?_⟩
  unfold INi at *
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < dd 𝕜 := by exact_mod_cast hd
  refine integrable_of_summable_shell_bound _ _ _ (fun j p => (p.1, Real.exp (-(j * Real.log 2)) • p.2))
    (fun j => ((1 + Real.exp (j * Real.log 2)) ^ A)⁻¹ * Real.exp ((x - 1) * (n * (dd 𝕜 * (j * Real.log 2)))))
    (fun j => Real.exp (n * (dd 𝕜 * (j * Real.log 2)))) hG ?_ ?_ ?_ (fun j => by positivity) (fun j => by positivity) ?_ ?_
  · refine (IwasawaIntegrandMeasurability.measurable_inI_of_continuous _ ?_).aestronglyMeasurable
    refine (continuous_ofReal.comp ((hW.norm.pow 2).div ((continuous_const.add UnitarityDiagonalMatrices.continuous_lastRow_gl.norm).pow A) fun g => ?_)).mul (ProductIntegral.cont_mp _)
    exact pow_ne_zero _ (ne_of_gt (by have := norm_nonneg (ArchimedeanWhittaker.lastRow₃ g); show (0 : ℝ) < 1 + ‖ArchimedeanWhittaker.lastRow₃ g‖; linarith))
  · intro j
    exact measurable_fst.prodMk ((measurable_const_smul (Real.exp (-(j * Real.log 2)))).comp measurable_snd)
  · intro j
    have e : (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) => (p.1, Real.exp (-(j * Real.log 2)) • p.2)) = Prod.map id (Real.exp (-(j * Real.log 2)) • ·) := rfl
    rw [e, ← Measure.map_prod_map _ _ measurable_id (measurable_const_smul _), Measure.map_id,
      Measure.map_addHaar_smul _ (Real.exp_pos _).ne', Measure.prod_smul_right]
    congr 2
    rw [abs_of_pos (by positivity), ← Real.exp_nat_mul, ← Real.exp_neg, Module.finrank_pi_fintype]
    congr 1
    simp [dd]; ring
  · have := summable_inv_one_add_exp_pow_mul_exp (x * n * dd 𝕜 * Real.log 2) (Real.log 2) A (by positivity) (mul_lt_mul_of_pos_right hA hL)
    refine this.congr fun j => ?_
    rw [mul_assoc ((1 + Real.exp (j * Real.log 2)) ^ A)⁻¹, ← Real.exp_add]
    congr 2; ring
  · rintro ⟨o, t⟩
    by_cases h : ∀ i, t i ≠ 0
    · set g := dg (fun i => Units.mk0 _ (h i)) * o with hg
      obtain ⟨j, h1, h2, h3⟩ := shell ‖ArchimedeanWhittaker.lastRow₃ g‖ (norm_pos_iff.2 (UnitarityDiagonalMatrices.lastRow_ne_zero₂ hn g))
      refine ⟨j, ?_⟩
      show ‖inI _ o t‖ ≤ _ * ‖inI _ o (Real.exp (-(j * Real.log 2)) • t)‖
      rw [nI _ _ _ h, norm_scaled_integrand _ _ _ _ h, ← hg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hz, UnitarityDiagonalMatrices.lastRow_scalar_mul hn, det_scalar_mul,
        Units.val_mk0, mp_sc _ _ _ (Matrix.det_ne_zero_of_left_inverse g.inv_val)]
      have hφ : 1 ≤ Φ (((Real.exp (-(j * Real.log 2)) : ℝ) : 𝕜) • ArchimedeanWhittaker.lastRow₃ g) :=
        hΦ1 _ (by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]; exact h2)
          (by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]; exact h3)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (mul_nonneg (by positivity) (hΦ0 _)), Complex.ofReal_re]
      refine (fin1 (‖W g‖ ^ 2) ‖mp g.val.det x‖ (∏ i : Fin n, ‖mp (t i) (2 * i.val - n)‖) ‖ArchimedeanWhittaker.lastRow₃ g‖ (Real.exp (j * Real.log 2)) _
        (Real.exp ((x - 1) * (n * (dd 𝕜 * (j * Real.log 2)))) * Real.exp (x * (n * (dd 𝕜 * -(j * Real.log 2)))) * Real.exp (-(n * (dd 𝕜 * -(j * Real.log 2)))))
        A (by positivity) (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _) (Real.exp_pos _) h1 hφ ?_).trans (le_of_eq ?_)
      · rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
      · ring
    · refine ⟨0, ?_⟩
      have : inI (fun g => ((‖W g‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ g‖) ^ A : ℝ) : ℂ) * mp g.val.det x) o t = 0 := by unfold inI; rw [dif_neg h]
      show ‖inI _ o t‖ ≤ _
      rw [this, norm_zero]
      positivity

end GeneralLinearForms.Proofs₂.WhittakerDyadicConvergence
