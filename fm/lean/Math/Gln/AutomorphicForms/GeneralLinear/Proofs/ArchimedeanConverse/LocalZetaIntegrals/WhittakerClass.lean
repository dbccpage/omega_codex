import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.CharacterBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.WhittakerNonvanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaWhittakerClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing (scalarMatrix_eq_diagonal_const mul_scalarMatrix_comm_field uni_one)
open GeneralLinearForms.Proofs₂.CellWordDerivatives (mp_bd norm_archimedeanChar_le_exp)

theorem main : ArchimedeanWhittaker.St_wf → InducedWhittakerFunctionGrowth := by
  intro hwf n c L hc f hf
  refine ⟨((hwf ℝ volume n c GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR hc) L).1 f hf, ?_⟩
  set K : ℝ := ∑ i : Fin n, (‖(L.getD i 0).2‖ + ‖((n : ℂ) - 1) / 2 - i.val‖) * (dd ℝ : ℝ) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨⌈K⌉₊, fun z g => ?_⟩
  have hz0 : 0 < ‖z.val‖ := norm_pos_iff.2 z.ne_zero
  set C : ℝ := ‖z.val‖ + ‖z.val‖⁻¹ with hCd
  have h1 : ‖z.val‖ ≤ C := by have := inv_pos.2 hz0; linarith
  have h2 : ‖z.val‖⁻¹ ≤ C := by linarith
  have hC1 : 1 ≤ C := by
    rcases le_total 1 ‖z.val‖ with h | h
    · linarith
    · have := (one_le_inv₀ hz0).2 h; linarith
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC1
  have hω : Wf volume c L f (blockScalarDiagonal n z * g) = (∏ i : Fin n, ch (L.getD i 0) z * mp z.val (((n : ℂ) - 1) / 2 - i.val)) * Wf volume c L f g := by
    unfold Wf
    have : (fun x : GL (Fin n) ℝ => f (x * (blockScalarDiagonal n z * g))) = (∏ i : Fin n, ch (L.getD i 0) z * mp z.val (((n : ℂ) - 1) / 2 - i.val)) • fun x => f (x * g) := by
      funext x
      have h := hf.2 1 (fun _ => z) (x * g) uni_one
      rw [one_mul, ← scalarMatrix_eq_diagonal_const] at h
      rw [← mul_assoc, mul_scalarMatrix_comm_field, mul_assoc, h]; rfl
    rw [this, map_smul]; rfl
  rw [hω, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_prod]
  calc ∏ i : Fin n, ‖ch (L.getD i 0) z * mp z.val (((n : ℂ) - 1) / 2 - i.val)‖
      ≤ ∏ i : Fin n, Real.exp ((‖(L.getD i 0).2‖ + ‖((n : ℂ) - 1) / 2 - i.val‖) * (dd ℝ : ℝ) * Real.log C) := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_mul]
        calc _ ≤ Real.exp (‖(L.getD i 0).2‖ * (dd ℝ * Real.log C)) * Real.exp (‖((n : ℂ) - 1) / 2 - i.val‖ * (dd ℝ * Real.log C)) :=
              mul_le_mul (norm_archimedeanChar_le_exp h1 h2 _) (mp_bd z.ne_zero h1 h2 _) (norm_nonneg _) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (K * Real.log C) := by rw [← Real.exp_sum, hK, Finset.sum_mul]
    _ ≤ Real.exp ((⌈K⌉₊ : ℝ) * Real.log C) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil K) hlog)
    _ = C ^ ⌈K⌉₊ := by rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]

end GeneralLinearForms.Proofs₂.ZetaWhittakerClass
