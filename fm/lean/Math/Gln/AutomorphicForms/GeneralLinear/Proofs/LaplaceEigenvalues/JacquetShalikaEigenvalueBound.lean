import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceJacquetShalika
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.LaplaceEigenvalues

theorem key (hsq : St_sq) (hLap : St_Lap) (hJS : MaassJacquetShalikaBound) (n N : ℕ) (c : ℂ) (φ : GL (Fin n) ℝ → ℂ) (h : LapFn N c φ) :
    ∃ (N' : ℕ) (l : Multiset ℂ) (φ' : GL (Fin n) ℝ → ℂ) (x : ℝ), MaassFn N' l φ' ∧ c = ((((n : ℝ) ^ 3 - n) / 24 - x / 2 : ℝ) : ℂ) ∧
      x ≤ ((l.map re).map (· ^ 2)).sum ∧ (∀ z ∈ l, |z.re| < 1 / 2) ∧ l.card = n ∧ 0 < n := by
  obtain ⟨N', l, φ', hM, hc⟩ := hLap n N c φ h
  obtain ⟨hre, hsym⟩ := hJS trivial n N' l φ' hM
  obtain ⟨x, hx, hle⟩ := hsq l hsym
  refine ⟨N', l, φ', x, hM, ?_, hle, hre, hM.2.2.2.1, hM.1⟩
  rw [hc, laplaceEigenvalue, hx]; push_cast; ring

end GeneralLinearForms.Proofs₂.LaplaceJacquetShalika
