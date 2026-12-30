import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassFormEigenvalue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LaplaceEigenvalues

theorem main : ClassicalMaassForms.InfinitesimalCharacterAlongIff → LaplaceEigenvalueReductionAlongMap → InfinitesimalCharacterLaplaceEigenvalue → St_cl := by
  intro h1 h2 h3 n H _ j F l c hI hL hF
  obtain ⟨g, hg⟩ : ∃ g, F g ≠ 0 := by
    by_contra h
    push Not at h
    exact hF (funext h)
  have a := (h3 n _ l ((h1 n H j F l).1 hI g)).2 1
  have b := ((h2 n H j F c).1 hL g).2 1
  rw [a] at b
  simp only [map_one, mul_one] at b
  exact (mul_right_cancel₀ hg b).symm

end GeneralLinearForms.Proofs₂.MaassFormEigenvalue
