import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetrisationInfinitesimalCharacter₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.LaplaceEigenvalues

theorem main : ConverseTheoremPreliminaries.St_r1 → GodementJacquet.CapelliCommutesRightTranslation → ClassicalMaassForms.PositiveDetKeepsInfinitesimalChar → ClassicalMaassForms.InfinitesimalCharacterSubspace → LaplaceEigenvalues.SymmetrisationInfinitesimalCharacter := by
  intro h1 hc hp hL n ψ l hψ
  have h := hp n ψ l hψ
  obtain ⟨P, hP, -⟩ := hL n _ (MonoidHom.id (GL (Fin n) ℝ)) l h.1
  have h2 : InfAt (MonoidHom.id _) (fun x => pl ψ (x * ep)) l := by
    refine ⟨h.1, (h1 n _ h.2.1).2.1 ep, fun u g => ?_⟩
    rw [hc n _ u g ep h.2.1, h.2.2]
  exact (hP _).1 (P.add_mem ((hP _).2 h) ((hP _).2 h2))

end GeneralLinearForms.Proofs₂.SymmetrisationInfinitesimalCharacter₂
