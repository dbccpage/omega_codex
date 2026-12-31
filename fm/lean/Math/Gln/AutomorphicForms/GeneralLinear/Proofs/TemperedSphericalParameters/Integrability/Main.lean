import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.Integrability.LpBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_int
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.HarishChandraFunction_xi GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem hold (hmat : ReductionTheory.St_mat) {μ Kp} (L : LF (K := 𝕜) μ (dd 𝕜) Kp) (c : GL (Fin (m + 1)) 𝕜 → ℂ) (hc : Continuous c) (σ : ℝ) (hσ : 0 < σ) (ν : Measure (SL (m + 1) 𝕜)) (hν : ν.IsHaarMeasure)
    (h : ∀ p : ℝ, 2 < p → MemLp (fun h => c h.1) (ENNReal.ofReal p) ν) : Integrable (fun h => ‖c h.1‖ * ph h.1 ^ (dd 𝕜 * (m + σ) / 2)) ν := by
  have : BorelSpace (SL (m + 1) 𝕜) := ⟨rfl⟩
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ dd 𝕜 := Nat.cast_nonneg _
  set δ := σ / (2 * m + σ + 1) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have δ2 : δ * (2 * m + σ + 1) = σ := by rw [hδ]; field_simp
  have hq : (2 - δ).HolderConjugate ((2 - δ) / (2 - δ - 1)) := Real.HolderConjugate.conjExponent (by linarith)
  have hp : 2 < (2 - δ) / (2 - δ - 1) := (lt_div_iff₀ (by linarith)).2 (by linarith)
  set a := dd 𝕜 * (m + σ) / 2 with ha
  have i1 := (h _ hp).integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  have i2 := (ph_lp_bound hmat L (a * (2 - δ) / (2 + δ)) (2 + δ) ((le_div_iff₀ (by linarith)).2 (by
    have : (m : ℝ) * (2 + δ) ≤ (m + σ) * (2 - δ) := by nlinarith
    have := mul_le_mul_of_nonneg_left this d0
    rw [ha]; linarith)) (by linarith) ν hν).integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at i1 i2
  refine ((i2.div_const (2 - δ)).add (i1.div_const ((2 - δ) / (2 - δ - 1)))).mono' ((hc.norm.measurable.mul (measurable_ph₃.pow_const _)).comp continuous_subtype_val.measurable).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have p0 := (lpBoundAuxiliary_pos x.1).le
  have := Real.young_inequality_of_nonneg (Real.rpow_nonneg p0 a) (norm_nonneg (c x.1)) hq
  rw [Real.norm_of_nonneg (by positivity), mul_comm]
  refine this.trans_eq ?_
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul p0, ← Real.rpow_mul p0, div_mul_cancel₀ _ (by linarith)]

theorem cover (D : ℝ) (D0 : 0 ≤ D) : ∃ (u : ℕ → 𝕜ˣ) (K : ℝ), 0 ≤ K ∧ (∀ x : GL (Fin (m + 1)) 𝕜, ‖x.val.det‖ ≤ D → (dd 𝕜 = 1 → 0 < RCLike.re x.val.det) → ∃ j, blockScalarDiagonal (m + 1) (u j) * x ∈ DeterminantShell 𝕜 (m + 1)) ∧
    ∀ j (x : GL (Fin (m + 1)) 𝕜), blockScalarDiagonal (m + 1) (u j) * x ∈ DeterminantShell 𝕜 (m + 1) → ‖x.val.det‖ ≤ K * (1 / 2) ^ j := by
  set r := (D + 1)⁻¹ with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have e : ∀ (j : ℕ) (x : GL (Fin (m + 1)) 𝕜) h, (blockScalarDiagonal (m + 1) (Units.mk0 ((2 ^ j * r : ℝ) : 𝕜) h) * x).val.det = ((2 ^ (m + 1)) ^ j * r ^ (m + 1) : ℝ) * x.val.det := fun j x h => by
    rw [det_scalar_mul₂, Units.val_mk0, ← RCLike.ofReal_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j]
  have ρ2 : (2 : ℝ) ≤ 2 ^ (m + 1) := le_self_pow₀ one_le_two m.succ_ne_zero
  refine ⟨fun j => Units.mk0 ((2 ^ j * r : ℝ) : 𝕜) (RCLike.ofReal_ne_zero.2 (by positivity)), 2 ^ (m + 1) / r ^ (m + 1), by positivity, fun x h1 h2 => ?_, fun j x hx => ?_⟩
  · have x0 := norm_pos_iff.2 (det_ne x)
    have y1 : r ^ (m + 1) * ‖x.val.det‖ ≤ 1 := by
      refine (mul_le_mul (pow_le_of_le_one r0.le r1 m.succ_ne_zero) (h1.trans (le_add_of_nonneg_right zero_le_one)) x0.le r0.le).trans_eq ?_
      rw [hr]; field_simp
    obtain ⟨z, z1, z2⟩ := exists_mem_Ico_zpow (x := r ^ (m + 1) * ‖x.val.det‖) (y := 2 ^ (m + 1)) (by positivity) (by linarith)
    have z0 : z ≤ 0 := (zpow_le_one_iff_right₀ (by linarith)).1 (z1.trans y1)
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat z0
    refine ⟨j, ?_⟩
    simp only [DeterminantShell, Set.mem_setOf_eq, e, norm_mul, RCLike.norm_ofReal, RCLike.re_ofReal_mul]
    rw [abs_of_pos (by positivity), mul_assoc]
    rw [zpow_add_one₀ (by positivity)] at z2
    rw [_root_.zpow_neg, zpow_natCast] at z1 z2
    exact ⟨⟨by rwa [inv_le_iff_one_le_mul₀' (by positivity)] at z1, by rwa [lt_inv_mul_iff₀ (by positivity)] at z2⟩, fun h => mul_pos (by positivity) (h2 h)⟩
  · have h := hx.1.2
    rw [e, norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)] at h
    have h2 : (2 : ℝ) ^ j ≤ (2 ^ (m + 1)) ^ j := pow_le_pow_left₀ zero_le_two ρ2 j
    rw [one_div, inv_pow (2 : ℝ), ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ r ^ (m + 1) * ‖x.val.det‖ by positivity)
    linarith

theorem main : ReductionTheory.St_mat → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ArchimedeanRankinSelberg.St_lin → ArchimedeanWhittakerIntegrals.St_sc → TemperedSphericalParameters.St_int := by
  intro hmat h1 h2 h3 𝕜 _ n ν c σ R hν hc hσ hz hp
  have := hν.1
  have hm : Measurable fun x : GL (Fin n) 𝕜 => ‖c x‖ * ‖x.val.det‖ ^ (dd 𝕜 * (σ + (n - 1) / 2)) := hc.norm.measurable.mul (continuous_det_val₂.norm.measurable.pow_const _)
  obtain rfl | ⟨m, rfl⟩ := n.eq_zero_or_eq_succ_pred.imp id fun h => (⟨_, h⟩ : ∃ m, n = m + 1)
  · have : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
    exact Integrable.of_finite
  obtain ⟨μ₀, Kp, L⟩ := lf h1 h2 h3 𝕜
  obtain ⟨μ, hμ, ht⟩ := tr m ν
  have d0 : (0 : ℝ) < dd 𝕜 := by exact_mod_cast L.pos
  set a := dd 𝕜 * (m + σ) / 2 with ha
  have a0 : 0 ≤ a := by positivity
  let F : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞ := fun x => ENNReal.ofReal (‖c x‖ * ph x ^ a)
  have hF : Measurable F := (hc.norm.measurable.mul (measurable_ph₃.pow_const _)).ennreal_ofReal
  have hFz : ∀ z x, F (blockScalarDiagonal (m + 1) z * x) = F x := fun z x => by simp only [F, hz, ph_scalar_mul]
  have hM : ∫⁻ x in DeterminantShell 𝕜 (m + 1), F x ∂ν < ⊤ := (ht F hF hFz).trans_lt (hold hmat L c hc σ hσ μ hμ (hp μ hμ)).lintegral_lt_top
  obtain ⟨u, K, K0, c1, c2⟩ := cover (𝕜 := 𝕜) (m := m) ((m + 1).factorial * |R| ^ (m + 1)) (by positivity)
  set B := {x : GL (Fin (m + 1)) 𝕜 | (∀ a b, ‖x.val a b‖ ≤ R) ∧ (ArchimedeanWhittaker.dd 𝕜 = 1 → 0 < RCLike.re x.val.det)} with hB
  set η := dd 𝕜 * σ / 2 with hη
  have η0 : 0 < η := by positivity
  set C := ((((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) * |R|)) ^ (m + 1)) ^ a * K ^ η with hC
  let S : ℕ → Set (GL (Fin (m + 1)) 𝕜) := fun j => (blockScalarDiagonal (m + 1) (u j) * ·) ⁻¹' DeterminantShell 𝕜 (m + 1)
  have hs := (summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one (x := 1 / 2) (by norm_num) (by norm_num) η0)).mul_left C
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)).2 ?_⟩
  calc _ ≤ ∫⁻ x in ⋃ j, B ∩ S j, _ ∂ν := lintegral_mono_set fun x hx => by
        obtain ⟨j, hj⟩ := c1 x (by
          have := Matrix.det_le (abv := NormedField.toAbsoluteValue 𝕜) (A := x.val) (x := |R|) fun a b => (hx.1 a b).trans (le_abs_self R)
          rw [nsmul_eq_mul, Fintype.card_fin] at this
          exact this) hx.2
        exact Set.mem_iUnion.2 ⟨j, hx, hj⟩
    _ ≤ ∑' j, _ := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (C * ((1 / 2) ^ η) ^ j) * ∫⁻ x in DeterminantShell 𝕜 (m + 1), F x ∂ν := ENNReal.tsum_le_tsum fun j => by
        rw [← (measurePreserving_mul_left ν (blockScalarDiagonal (m + 1) (u j))).setLIntegral_comp_preimage sh_meas hF, ← lintegral_const_mul _ (by simpa only [hFz] using hF)]
        refine le_trans (lintegral_mono_ae ((ae_restrict_of_forall_mem ?_ fun x hx => ?_))) (lintegral_mono_set Set.inter_subset_right)
        · refine MeasurableSet.inter (MeasurableSet.inter ?_ pos_open.measurableSet) (measurable_const_mul _ sh_meas)
          show MeasurableSet {x : GL (Fin (m + 1)) 𝕜 | ∀ a b, ‖x.val a b‖ ≤ R}
          simp only [Set.setOf_forall]
          exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => (isClosed_le (Units.continuous_val.matrix_elem a b).norm continuous_const).measurableSet
        rw [hFz, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have x0 := norm_pos_iff.2 (det_ne x)
        have p0 := lpBoundAuxiliary_pos x
        have n0 := matrixNorm_pos x
        have e1 : dd 𝕜 * (σ + (((m + 1 : ℕ) : ℝ) - 1) / 2) = a + η := by rw [ha, hη]; push_cast; ring
        have e2 : ‖x.val.det‖ ^ a = (nm x ^ (m + 1)) ^ a * ph x ^ a := by
          rw [← Real.mul_rpow (by positivity) p0.le, ph, mul_div_cancel₀ _ (by positivity)]
        have e3 : nm x ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) * |R|) :=
          (Finset.sum_le_sum (g := fun _ => ((m + 1 : ℕ) : ℝ) * |R|) fun a _ => (Finset.sum_le_sum (g := fun _ => |R|) fun b _ => (hx.1.1 a b).trans (le_abs_self R)).trans (by simp)).trans (by simp)
        have e4 := Real.rpow_le_rpow x0.le (c2 j x hx.2) η0.le
        rw [Real.mul_rpow K0 (by positivity), ← Real.rpow_pow_comm (by positivity)] at e4
        have e5 := Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ n0.le e3 (m + 1)) a0
        rw [e1, Real.rpow_add x0, e2, hC]
        have := mul_le_mul_of_nonneg_right (mul_le_mul e5 e4 (by positivity) (by positivity)) (show 0 ≤ ‖c x‖ * ph x ^ a by positivity)
        linarith
    _ < ⊤ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_int
