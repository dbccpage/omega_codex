import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightShiftedSection

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem bn1 : HasEntriesBoundedBy 1 (1 : GL (Fin n) 𝕜) := fun a b => by
  have e : (1 : GL (Fin n) 𝕜).inv = 1 := rfl
  rw [e, Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

theorem modulus_mul_rclike (x y : 𝕜) : md (x * y) = md x * md y := by unfold md; rw [norm_mul, mul_pow]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem tfin (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) (W : GL (Fin n) 𝕜 → ℂ) (c Nt : ℕ)
    (hc : ∀ N : ℕ, ∃ (C : ℝ) (M : ℕ), ∀ (t : Fin r → 𝕜ˣ) (Y : Fin r → Fin (n - r - 1) → 𝕜) (o : GL (Fin r) 𝕜) (g : GL (Fin n) 𝕜) (B : ℝ), IsUnitaryGL o → 1 ≤ B → HasEntriesBoundedBy B g →
      ‖W (sg n ^ r * hY (dg t * o) Y * g)‖ * ((∏ i : Fin r, (1 + if i.val = 0 then ‖(t i).val‖⁻¹ else 0) * (1 + if i.val + 1 < r then ‖(rt t i).val‖ else 0)) * (1 + ‖fun a k => (t a).val⁻¹ * Y a k‖)) ^ N ≤
        C * B ^ M * (hgt t * (1 + ‖fun a k => (t a).val⁻¹ * Y a k‖)) ^ c)
    (hNt : Integrable (fun t : Fin r → 𝕜 => ∏ i, ((1 + ‖t i‖) ^ Nt)⁻¹) (Measure.pi fun _ => μ))
    (E : Fin r → ℝ) (hE0 : ∀ i, E i < 0)
    (hE : ∀ i, E i - ((n : ℝ) - r) / 2 ≤ -((c + 0 + (Module.finrank ℝ (Fin r → Fin (n - r - 1) → 𝕜) + 1) + Nt : ℕ) : ℝ)) :
    ∫⁻ o, ∫⁻ t : Fin r → 𝕜, DualIntegrandWeight μ n W (gm (of.symm (diagonal t)) * o) * ENNReal.ofReal (∏ i : Fin r, md (t i) ^ E i) ∂(Measure.pi fun _ => μ) ∂ν < ∞ := by
  set K₀ : ℕ := Module.finrank ℝ (Fin r → Fin (n - r - 1) → 𝕜) + 1 with hK
  have hd : 1 ≤ dd 𝕜 := by
    have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
    exact Module.finrank_pos
  obtain ⟨L, hL⟩ := Finite.exists_le (fun i => -(E i - ((n : ℝ) - r) / 2))
  set N₁ : ℕ := ⌈((c + 0 : ℕ) : ℝ) + dd 𝕜 * L⌉₊ with hN₁
  obtain ⟨C, M, hCM⟩ := hc (r * N₁ + c + K₀)
  set Kc : ℝ := |C| * |(1 : ℝ)| * (2 ^ (c + 0 + K₀ + Nt)) ^ r with hKc
  set IY : ℝ≥0∞ := ∫⁻ Y, ENNReal.ofReal (((1 + ‖Y‖) ^ K₀)⁻¹) ∂muM μ r (n - r - 1) with hIYd
  have hIY : IY < ∞ := (LeftMajorant.integrable_inv_one_add_norm_pow_matrix μ hμ r (n - r - 1)).lintegral_lt_top
  have key : ∀ o, IsUnitaryGL o → ∀ t : Fin r → 𝕜, DualIntegrandWeight μ n W (gm (of.symm (diagonal t)) * o) * ENNReal.ofReal (∏ i : Fin r, md (t i) ^ E i) ≤
      ENNReal.ofReal (Kc * ∏ i, ((1 + ‖t i‖) ^ Nt)⁻¹) * IY := by
    intro o ho t
    by_cases h : ∀ i, t i ≠ 0
    swap
    · push Not at h
      obtain ⟨i0, h0⟩ := h
      rw [prod_eq_zero (mem_univ i0) (by rw [h0, modulus_zero_eq, Real.zero_rpow (hE0 i0).ne]), ENNReal.ofReal_zero, mul_zero]
      exact zero_le
    set T : Fin r → 𝕜ˣ := fun i => Units.mk0 _ (h i) with hT
    have hg : gm (of.symm (diagonal t)) = dg T := LastRowIntegrationFormula.gm_eq (dg T) rfl
    have hu : ∀ i, 0 < ‖(T i).val‖ := fun i => norm_pos_iff.2 (T i).ne_zero
    have hdet : md (dg T * o).val.det = ∏ i, md (t i) := by
      rw [Units.val_mul, det_mul, modulus_mul_rclike, modulus_det_eq_one_of_unitary o ho, mul_one]
      have : (dg T).val.det = ∏ i, t i := by simp [dg, det_diagonal, hT]
      rw [this, modulus_finset_prod]
    have hm : ∀ i, 0 < md (t i) := fun i => md_pos (h i)
    have hp : (∏ i, md (t i)) ^ (-((n : ℝ) - r) / 2) * ∏ i, md (t i) ^ E i = ∏ i, (‖(T i).val‖ ^ dd 𝕜) ^ (E i - ((n : ℝ) - r) / 2) := by
      rw [← Real.finsetProd_rpow _ _ (fun i _ => (hm i).le), ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_add (hm i)]
      have : -((n : ℝ) - r) / 2 + E i = E i - ((n : ℝ) - r) / 2 := by ring
      rw [this]; rfl
    unfold DualIntegrandWeight
    rw [hg, hdet, mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (prod_nonneg fun i _ => (hm i).le) _), hp,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hIYd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun Y => ?_
    have hKn : 0 ≤ Kc * ∏ i, ((1 + ‖t i‖) ^ Nt)⁻¹ := by positivity
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hKn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hρ : ∀ i (h : i.val + 1 < r), ‖(rt T i).val‖ = ‖(T i).val‖ / ‖(T ⟨i.val + 1, h⟩).val‖ := fun i h => by
      simp [rt, h, div_eq_mul_inv]
    have w1 := hCM T Y o 1 1 ho le_rfl bn1
    rw [mul_one] at w1
    have := LeftMajorant.asm r c 0 K₀ Nt N₁ (dd 𝕜) hd (fun i => ‖(T i).val‖) (fun i => E i - ((n : ℝ) - r) / 2) _ _ ‖Y‖ _ 1 C 1 (1 ^ M) hu
      (LeftMajorant.one_le_prod_one_add_ite r _ (fun i => ‖(rt T i).val‖) (fun i => (hu i).le) (fun i => norm_nonneg _))
      (LeftMajorant.chain r _ (fun i => ‖(rt T i).val‖) hu hρ) (by linarith [norm_nonneg (fun a k => (T a).val⁻¹ * Y a k)])
      (norm_nonneg _) zero_le_one (by positivity) (norm_nonneg _) w1 (by simp) (LeftMajorant.one_add_norm_le_rescaled_mul_prod r _ T Y) (fun i => ?_) hE
    · rw [mul_one, one_pow, one_mul] at this
      exact this
    · have hN := Nat.le_ceil (((c + 0 : ℕ) : ℝ) + dd 𝕜 * L)
      rw [← hN₁] at hN
      have hdd : (0 : ℝ) ≤ dd 𝕜 := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left (hL i) hdd
      linarith
  have := hν.1
  calc _ ≤ ∫⁻ _o : GL (Fin r) 𝕜, ∫⁻ t : Fin r → 𝕜, ENNReal.ofReal (Kc * ∏ i, ((1 + ‖t i‖) ^ Nt)⁻¹) * IY ∂(Measure.pi fun _ => μ) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hν.2.1] with o ho
        exact lintegral_mono (key o ho)
    _ = (∫⁻ t : Fin r → 𝕜, ENNReal.ofReal (Kc * ∏ i, ((1 + ‖t i‖) ^ Nt)⁻¹) ∂(Measure.pi fun _ => μ)) * IY := by
        rw [lintegral_const, measure_univ, mul_one, lintegral_mul_const' _ _ hIY.ne]
    _ < ∞ := ENNReal.mul_lt_top (hNt.const_mul Kc).lintegral_lt_top hIY

end GeneralLinearForms.Proofs₂.RightTriangularIntegral
