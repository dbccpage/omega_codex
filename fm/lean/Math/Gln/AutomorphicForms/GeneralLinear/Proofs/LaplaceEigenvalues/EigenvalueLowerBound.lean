import Gln.AutomorphicForms.GeneralLinear.Proofs.LaplaceEigenvalues.JacquetShalikaEigenvalueBound
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceEigenvalueLowerBound
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.LaplaceEigenvalues

theorem main : St_sq → St_Lap → CuspidalLaplaceEigenvalueBound := by
  intro hsq hLap P H hJS hP hp n N c φ h
  obtain ⟨N', l, φ', x, hM, hc, hle, -, -, -⟩ := LaplaceJacquetShalika.key hsq hLap hJS n N c φ h
  refine ⟨_, hc, fun hn => ?_⟩
  have h0 := hP hp n N' l φ' hM hn
  have : ((l.map re).map (· ^ 2)).sum = 0 := by
    rw [Multiset.map_map]
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    simp [h0 z hz]
  show ((n : ℝ) ^ 3 - n) / 24 ≤ ((n : ℝ) ^ 3 - n) / 24 - x / 2
  linarith

end GeneralLinearForms.Proofs₂.LaplaceEigenvalueLowerBound
