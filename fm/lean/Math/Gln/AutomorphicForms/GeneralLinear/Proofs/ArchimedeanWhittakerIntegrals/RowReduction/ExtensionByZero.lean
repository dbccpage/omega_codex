import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.Integrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.PartialFourierIntegrability GeneralLinearForms.Proofs₂.L_j35

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem continuousAt_extendByZero_of_isUnit (F : GL (Fin n) 𝕜 → ℂ) (hF : Continuous F) (x : Mx n 𝕜) (hx : IsUnit (of x)) : ContinuousAt (ex0 F) x := by
  refine (hF.continuousAt.comp (continuousAt_toUnit x hx)).congr ?_
  filter_upwards [unit_open.mem_nhds hx] with z hz
  have hz' : IsUnit (of z) := hz
  simp [ex0, uf, hz']

theorem continuous_extendByZero_of_norm_le (F : GL (Fin n) 𝕜 → ℂ) (hF : Continuous F) (g : Mx n 𝕜 → ℝ) (hg : Continuous g)
    (hb : ∀ x : GL (Fin n) 𝕜, ‖F x‖ ≤ g (fun a b => x.val a b) * md (dt x).val) : Continuous (ex0 F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : IsUnit (of x)
  · exact continuousAt_extendByZero_of_isUnit F hF x hx
  · have e0 : ex0 F x = 0 := by unfold ex0; rw [dif_neg hx]
    have c1 : Continuous fun y : Mx n 𝕜 => |g y| * md (of y).det := by
      have c0 : Continuous fun y : Mx n 𝕜 => (of y).det := Continuous.matrix_det continuous_id
      unfold md; exact hg.abs.mul (c0.norm.pow _)
    have d0 : (of x).det = 0 := by
      by_contra h; exact hx ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    have dd0 : dd 𝕜 ≠ 0 := by have := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.one_le_realDegree₂ (𝕜 := 𝕜); omega
    have t1 : Tendsto (fun y : Mx n 𝕜 => |g y| * md (of y).det) (𝓝 x) (𝓝 0) := by
      have := c1.tendsto x
      simpa [md, d0, dd0] using this
    unfold ContinuousAt
    rw [e0]
    refine squeeze_zero_norm (fun y => ?_) t1
    by_cases hy : IsUnit (of y)
    · have e1 : ex0 F y = F hy.unit := by unfold ex0; rw [dif_pos hy]
      rw [e1]
      refine le_trans (hb hy.unit) ?_
      have : 0 ≤ md (dt hy.unit).val := by unfold md; positivity
      exact mul_le_mul_of_nonneg_right (le_abs_self _) this
    · have e1 : ex0 F y = 0 := by unfold ex0; rw [dif_neg hy]
      rw [e1, norm_zero]
      have : 0 ≤ md (of y).det := by unfold md; positivity
      positivity

theorem mul_mul_mul_pow_le_of_three_bounds {w p T L A B S C0 C1 K2 : ℝ} {M N : ℕ} (hw : 0 ≤ w) (hp : 0 ≤ p) (hT : 0 ≤ T) (hL : 1 ≤ L) (hA : 1 ≤ A) (hB : 1 ≤ B) (hS : 0 < S)
    (h0 : w * L ^ N ≤ C0 * (A * S * B) ^ M) (h1 : p * B ^ M ≤ C1) (h2 : T * S ^ M ≤ K2) : w * T * p * L ^ N ≤ C0 * C1 * K2 * A ^ M := by
  have pA : 0 < A := by linarith
  have pB : 0 < B := by linarith
  have pL : 0 < L := by linarith
  have q1 : 0 < (A * S * B) ^ M := by positivity
  have c0 : 0 ≤ C0 := by
    by_contra h
    have : C0 * (A * S * B) ^ M < 0 := mul_neg_of_neg_of_pos (not_le.1 h) q1
    have : 0 ≤ w * L ^ N := by positivity
    linarith
  have c1 : 0 ≤ C1 := le_trans (by positivity) h1
  have k1 : (w * L ^ N) * (p * B ^ M) ≤ (C0 * (A * S * B) ^ M) * C1 := mul_le_mul h0 h1 (by positivity) (by positivity)
  have k2 : (w * L ^ N) * (p * B ^ M) * T ≤ (C0 * (A * S * B) ^ M) * C1 * T := mul_le_mul_of_nonneg_right k1 hT
  have q2 : 0 < B ^ M := by positivity
  have k3 : (w * T * p * L ^ N) * B ^ M ≤ (C0 * C1 * K2 * A ^ M) * B ^ M := by
    calc (w * T * p * L ^ N) * B ^ M = (w * L ^ N) * (p * B ^ M) * T := by ring
      _ ≤ (C0 * (A * S * B) ^ M) * C1 * T := k2
      _ = C0 * C1 * (T * S ^ M) * A ^ M * B ^ M := by rw [mul_pow, mul_pow]; ring
      _ ≤ (C0 * C1 * K2 * A ^ M) * B ^ M := by
        apply mul_le_mul_of_nonneg_right _ q2.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
  exact le_of_mul_le_mul_right k3 q2

theorem dec (Φ : 𝓢(RowVectorSpace 𝕜 m, ℂ)) (M : ℕ) : ∃ C, ∀ v, ‖Φ v‖ * (1 + ‖v‖) ^ M ≤ C := by
  refine ⟨2 ^ M * ((Finset.Iic (M, 0)).sup fun q : ℕ × ℕ => SchwartzMap.seminorm ℝ q.1 q.2) Φ, fun v => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl Φ v
  rw [norm_iteratedFDeriv_zero, mul_comm] at this
  exact this

theorem c_snoc : Continuous fun p : Fr 𝕜 m × RowVectorSpace 𝕜 m => (Fin.snoc (α := fun _ => Fin (m + 1) → 𝕜) p.1 p.2 : Mx (m + 1) 𝕜) := by
  refine continuous_pi fun a => ?_
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp only [Fin.snoc_last]; exact continuous_snd
  · simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem schwartzSection_eq_modulus_inv_mul_integral (hlin : ArchimedeanRankinSelberg.St_lin) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (Φ : 𝓢(RowVectorSpace 𝕜 m, ℂ)) (x : GL (Fin (m + 1)) 𝕜) :
    RowFourierIntegral μ Φ x = (((md (dt x).val)⁻¹ : ℝ) : ℂ) * ∫ z, Φ z * ek (∑ i, z i * x⁻¹.val i 0) ∂(Measure.pi fun _ => μ) := by
  have hG : Continuous (fun z : RowVectorSpace 𝕜 m => Φ z * ek (∑ i, z i * x⁻¹.val i 0)) := by
    refine Φ.continuous.mul (continuous_additiveCharacter₅.comp ?_)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have := cov hlin μ hμ x _ hG
  rw [show (dt x).val = x.val.det from rfl, ← this]
  unfold RowFourierIntegral
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  have : ∑ i, (c ᵥ* x.val) i * x⁻¹.val i 0 = c 0 := by
    have h : ((c ᵥ* x.val) ᵥ* x⁻¹.val) 0 = c 0 := by
      rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
    simpa [Matrix.vecMul, dotProduct] using h
  simp only [this]

end GeneralLinearForms.Proofs₂.LastRowContinuity
