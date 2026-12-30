import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BolIdentity.LeftDerivatives

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedFunctionDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.BolIdentity

variable {u φ : ℂ → ℂ}

theorem contDiff_of_smoothOn_univ (h : SO Set.univ u) : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun w => h w trivial
theorem so_cont (h : SO Set.univ u) : Continuous u := (contDiff_of_smoothOn_univ h).continuous
theorem fd_cont (h : SO Set.univ u) (v : ℂ) : Continuous fun w => fderiv ℝ u w v :=
  ((contDiff_of_smoothOn_univ h).continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_dbar₂ (hφ : HasCompactSupport φ) : HasCompactSupport (db φ) :=
  hφ.mono' fun w hw => by
    by_contra h
    exact hw (by simp [db, fderiv_of_notMem_tsupport ℝ h])
theorem hasCompactSupport_iterate_db (hφ : HasCompactSupport φ) (k : ℕ) : HasCompactSupport (db^[k] φ) := by
  induction k with
  | zero => exact hφ
  | succ k ih => rw [Function.iterate_succ_apply']; exact hasCompactSupport_dbar₂ ih

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure]

theorem integration_by_parts_fderiv (hu : SO Set.univ u) (hφ : SO Set.univ φ) (hc : HasCompactSupport φ) (v : ℂ) :
    Integrable (fun w => fderiv ℝ u w v * φ w) μ ∧ Integrable (fun w => u w * fderiv ℝ φ w v) μ ∧
    ∫ w, u w * fderiv ℝ φ w v ∂μ = - ∫ w, fderiv ℝ u w v * φ w ∂μ := by
  have i1 : Integrable (fun w => fderiv ℝ u w v * φ w) μ :=
    ((fd_cont hu v).mul (so_cont hφ)).integrable_of_hasCompactSupport hc.mul_left
  have i2 : Integrable (fun w => u w * fderiv ℝ φ w v) μ :=
    ((so_cont hu).mul (fd_cont hφ v)).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_left
  have i3 : Integrable (fun w => u w * φ w) μ :=
    ((so_cont hu).mul (so_cont hφ)).integrable_of_hasCompactSupport hc.mul_left
  exact ⟨i1, i2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3 (fun x _ => hu.diff trivial) (fun x _ => hφ.diff trivial)⟩

theorem integral_dbar_mul_eq_neg (hu : SO Set.univ u) (hφ : SO Set.univ φ) (hc : HasCompactSupport φ) :
    ∫ w, db u w * φ w ∂μ = - ∫ w, u w * db φ w ∂μ := by
  obtain ⟨a1, a2, a3⟩ := integration_by_parts_fderiv μ hu hφ hc 1
  obtain ⟨b1, b2, b3⟩ := integration_by_parts_fderiv μ hu hφ hc I
  have e1 : (fun w => db u w * φ w) = fun w => (1 / 2 : ℂ) * (fderiv ℝ u w 1 * φ w) + (I / 2) * (fderiv ℝ u w I * φ w) := by
    funext w; unfold db; ring
  have e2 : (fun w => u w * db φ w) = fun w => (1 / 2 : ℂ) * (u w * fderiv ℝ φ w 1) + (I / 2) * (u w * fderiv ℝ φ w I) := by
    funext w; unfold db; ring
  rw [e1, e2, integral_add (a1.const_mul _) (b1.const_mul _), integral_add (a2.const_mul _) (b2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, a3, b3]
  ring

theorem integration_by_parts_iterate_dbar (hφ : SO Set.univ φ) (hc : HasCompactSupport φ) (k : ℕ) : ∀ u, SO Set.univ u →
    ∫ w, db^[k] u w * φ w ∂μ = (-1) ^ k * ∫ w, u w * db^[k] φ w ∂μ := by
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    rw [Function.iterate_succ_apply, ih _ hu.d1, integral_dbar_mul_eq_neg μ hu (hφ.it k) (hasCompactSupport_iterate_db hc k), Function.iterate_succ_apply', pow_succ]
    ring

theorem iterate_dbar_zero (k : ℕ) : db^[k] (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, show db (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 from funext fun w => dbar_const₂ 0 w, ih]
theorem iterate_dbar_const (a : ℂ) (k : ℕ) (hk : 0 < k) : db^[k] (fun _ => a) = fun _ => 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply, show db (fun _ : ℂ => a) = fun _ => 0 from funext fun w => dbar_const₂ a w, iterate_dbar_zero]

end GeneralLinearForms.Proofs₂.InducedFunctionDecay
