import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Sorting.CutoffIntegralBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BolIdentity.TorusCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.SuperdiagonalContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedFunctionDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.BolIdentity

theorem van (μ : Measure ℂ) [μ.IsAddHaarMeasure] (h : ℂ → ℂ) (hh : SO Set.univ h) (k : ℕ) (hk : 0 < k) (hI : Integrable (db^[k] h) μ)
    (C a : ℝ) (ha : a < k - 2) (hb : ∀ y, 1 ≤ ‖y‖ → ‖h y‖ ≤ C * ‖y‖ ^ a) : ∫ y, db^[k] h y ∂μ = 0 := by
  obtain ⟨K, hK⟩ := bound μ h hh k hk C a hb
  have T1 : Tendsto (fun R : ℝ => ∫ w, db^[k] h w * th (((R⁻¹ : ℝ) : ℂ) * w) ∂μ) atTop (𝓝 (∫ y, db^[k] h y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖db^[k] h w‖) (Eventually.of_forall fun R => ?_)
      (Eventually.of_forall fun R => Eventually.of_forall fun w => ?_) hI.norm (Eventually.of_forall fun w => ?_)
    · exact hI.aestronglyMeasurable.mul ((so_cont th_so).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (th_le _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max 1 ‖w‖)] with R hR
      have R0 : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hR)
      rw [th_one, mul_one]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ R0, mul_one]
      exact le_trans (le_max_right _ _) hR
  have T2 : Tendsto (fun R : ℝ => ∫ w, db^[k] h w * th (((R⁻¹ : ℝ) : ℂ) * w) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => K * R ^ (-((k : ℝ) - 2 - a))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have R0 : 0 < R := by linarith
      refine le_of_le_of_eq (hK R hR) ?_
      congr 1
      rw [← Real.rpow_natCast R 2, ← Real.rpow_natCast (R⁻¹) k, Real.inv_rpow R0.le, ← Real.rpow_neg R0.le, ← Real.rpow_add R0, ← Real.rpow_add R0]
      congr 1; push_cast; ring
    · simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (k : ℝ) - 2 - a)).const_mul K
  exact tendsto_nhds_unique T1 T2

variable {n : ℕ}

theorem mul_permMatrix_apply₆ (π : Equiv.Perm (Fin n)) (g : GL (Fin n) ℂ) (a b : Fin n) : (g * pm π).val a (π b) = g.val a b := by
  have := CellParametrisation.mul_permMatrix_inv_apply₃ π (g * pm π) a b
  rw [mul_inv_cancel_right] at this
  exact this.symm

theorem ex_single_mul_sw (el : ElementaryMatricesGenerateUnipotent) {p q : Fin n} (hne : p ≠ q) (w : ℂ) : ex (single q p w) * transpositionMatrix₂ p q = transpositionMatrix₂ p q * ex (single p q w) := by
  apply Units.ext; ext a b
  obtain ⟨b, rfl⟩ := (Equiv.swap p q).surjective b
  unfold transpositionMatrix₂
  rw [mul_permMatrix_apply₆, JacquetFunctionalTransitivity.permMatrix_mul_apply₈, val_exp_single_eq_one_add el hne.symm, val_exp_single_eq_one_add el hne]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  have h1 : (Equiv.swap p q a = Equiv.swap p q b) ↔ a = b := (Equiv.swap p q).injective.eq_iff
  have h2 : (p = Equiv.swap p q a) ↔ q = a := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
  have h3 : (q = Equiv.swap p q b) ↔ p = b := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
  simp only [h1, h2, h3]

theorem normCharacter₂ (x : CharacterEntry) (t : ℂˣ) : ‖ch x t‖ = ‖t.val‖ ^ (2 * x.2.re) := by
  have t0 : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  rw [ch_eq_phase_pow_mul_exp_log_norm, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self t0.ne', _root_.one_zpow, one_mul, Complex.norm_exp,
    Real.rpow_def_of_pos t0]
  congr 1
  simp; ring
theorem norm_modulusPower_eq_rpow (t : ℂˣ) (s : ℂ) : ‖mp t.val s‖ = ‖t.val‖ ^ (2 * s.re) := by
  have t0 : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  rw [mp_form, Complex.norm_exp, Real.rpow_def_of_pos t0]
  congr 1
  simp; ring

theorem decay (k1 : St_k1) (el : ElementaryMatricesGenerateUnipotent) (bru : SimpleRootBruhatDecomposition) (p q : Fin n) (hpq : p.val + 1 = q.val) (L : List CharacterEntry) (f : GL (Fin n) ℂ → ℂ) (hf : f ∈ NormalisedPrincipalSeries L)
    (g : GL (Fin n) ℂ) : ∃ C : ℝ, ∀ y : ℂ, 1 ≤ ‖y‖ → ‖f (transpositionMatrix₂ p q * ex (single p q y) * g)‖ ≤ C * ‖y‖ ^ (-2 * (L.getD p 0 - L.getD q 0).2.re - 2) := by
  have hne : p ≠ q := fun h => by rw [h] at hpq; omega
  have hr : Fin.rev q ≠ Fin.rev p := fun h => hne (Fin.rev_injective h).symm
  have sm' : Sm (fun x => f (wl n * x)) := ((k1 ℂ n f f hf.1 hf.1).2.1 (wl n)).2
  have cH := so_cont (so_Fg el hr sm' ((wl n)⁻¹ * g))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn cH.continuousOn
  refine ⟨C, fun y hy => ?_⟩
  have y0 : y ≠ 0 := fun h => by rw [h] at hy; simp at hy; linarith
  have yp : 0 < ‖y‖ := norm_pos_iff.2 y0
  obtain ⟨y₁, t, hy₁, ht, htp, htq, hb⟩ := bru ℂ n p q (Units.mk0 y y0) hpq
  have e : transpositionMatrix₂ p q * ex (single p q y) * g =
      y₁ * dg t * (wl n * (ex (single (Fin.rev q) (Fin.rev p) ((Units.mk0 y y0)⁻¹ : ℂˣ).val) * ((wl n)⁻¹ * g))) := by
    have := congrArg (· * ((wl n)⁻¹ * g)) hb
    simpa [mul_assoc] using this
  rw [e, hf.2 y₁ t _ hy₁, norm_mul, mul_comm]
  have np : ‖(t p).val‖ = ‖y‖⁻¹ := by rcases htp with h | h <;> simp [h]
  have nq : ‖(t q).val‖ = ‖y‖ := by
    have := congrArg (fun u : ℂˣ => ‖u.val‖) htq
    simp only [Units.val_mul, norm_mul, np, Units.val_neg, Units.val_one, norm_neg, norm_one] at this
    field_simp at this
    exact this
  refine mul_le_mul (hC _ ?_) (le_of_eq ?_) (norm_nonneg _) (le_trans (norm_nonneg _) (hC 0 (by simp)))
  · simp only [Units.val_inv_eq_inv_val, Units.val_mk0, mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hy
  · rw [Fintype.prod_eq_mul p q hne (fun i hi => by rw [ht i hi.1 hi.2, complexChar_one]; simp [mp_one])]
    rw [norm_mul, norm_mul, norm_mul, normCharacter₂, normCharacter₂, norm_modulusPower_eq_rpow, norm_modulusPower_eq_rpow, np, nq, Real.inv_rpow yp.le, Real.inv_rpow yp.le, ← Real.rpow_neg yp.le,
      ← Real.rpow_neg yp.le, ← Real.rpow_add yp, ← Real.rpow_add yp, ← Real.rpow_add yp]
    congr 1
    have : (q.val : ℝ) = p.val + 1 := by rw [← hpq]; push_cast; ring
    simp [this]
    ring

end GeneralLinearForms.Proofs₂.InducedFunctionDecay
