import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.AdelicLevelFunctions

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnimodularTransfer
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem map_algebraMap_mapGL_rat {n : ℕ} (σ : SpecialLinearGroup (Fin n) ℤ) :
    GeneralLinearGroup.map (algebraMap ℚ ℝ) (SpecialLinearGroup.mapGL ℚ σ) = integralToRealGL σ := by
  refine Matrix.GeneralLinearGroup.ext fun a b => ?_
  simp [SpecialLinearGroup.mapGL, GeneralLinearGroup.map]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → St_row → RationalInfinityToFiniteTransfer → IntegralUnipotentInvariance := by
  intro _ _ hrow hup n N χ τ e M Ψ σ x hL hU
  have h := hup n N χ τ e M Ψ (SpecialLinearGroup.mapGL ℚ σ) 1 1 x hL isCoprime_one_left (map_one _) (fun w => Or.inr ⟨map_one _, (hrow n N w 1 1).2 σ (fun b => by
    have : (σ.val - (1 : ℤ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) (Fin.last n) b = 0 := by
      rw [one_smul, Matrix.sub_apply, Matrix.one_apply]
      rcases eq_or_ne (Fin.last n) b with rfl | hb
      · rw [hU.2, if_pos rfl, sub_self]
      · rw [hU.1 _ _ (lt_of_le_of_ne (Fin.le_last b) hb.symm), if_neg hb, sub_self]
    rw [this]; exact dvd_zero _)⟩)
  rw [map_algebraMap_mapGL_rat] at h
  rw [h]; simp

end GeneralLinearForms.Proofs₂.UnimodularTransfer
