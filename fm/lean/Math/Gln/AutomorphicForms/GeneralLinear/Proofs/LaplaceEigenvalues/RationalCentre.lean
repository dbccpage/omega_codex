import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.RationalCentre

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceRationalCentre
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.Proofs₂.RationalCentre₂

theorem main : ConverseTheoremPreliminaries.St_base → ClassicalMaassForms.St_q0 → LaplaceEigenvalues.PositiveRealScalarAtInfinity := by
  intro hB h0 n τ e t ht
  obtain ⟨-, -, h3, -⟩ := h0 n τ e
  obtain ⟨-, hz1, hz2⟩ := (hB.ln ℚ).zr (Real.log t.val)
  refine ⟨Real.log t.val, ?_⟩
  rw [h3 (blockScalarDiagonal n (zr ℚ (Real.log t.val))) (fun v => by
    unfold gv; rw [map_blockScalar _ _ _ _ 1 (by simpa using hz2 v)]; exact blockScalar_one _ _)]
  congr 1
  unfold gr
  apply map_blockScalar
  simp only [RingHom.comp_apply, hz1, Module.finrank_self, Nat.cast_one, div_one, Real.exp_log ht]
  rfl

end GeneralLinearForms.Proofs₂.LaplaceRationalCentre
