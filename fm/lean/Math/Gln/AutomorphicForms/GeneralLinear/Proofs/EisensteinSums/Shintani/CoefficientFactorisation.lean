import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.FourierWhittakerExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShintaniCoefficientFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.MirabolicFactorization

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.PieriFunctionUniqueness → SymmetricFunctions.ShintaniFormula₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicCoefficientProperties → FourierCoefficientKeepsSatake → WhittakerFactorisationAtPlace := by
  intro hq huq hsh hb hc hpsi hmat _ h2 h5 k _ _ _ n c D v ϖ a hD hϖ ha
  refine ⟨sel n a, fun φ S t g cφ hφ hsat hv hB hg => ?_⟩
  have hp0 : psi (0 : Ad k) = 1 := by
    have := (hpsi k).2.2.2.1 0
    rwa [map_zero] at this
  have hP := loc ((hq k).1 v) hsh (hb k) (hc k n) (hpsi k).1 hp0 (co c 0 φ) c D ϖ a hD hϖ ha (h5 k n c φ 0 v a cφ hsat)
    (fun y g hy => (h2 k n c φ n cφ hφ 0 (Nat.zero_le _)).2.2.1 y g (((hmat (Ad k) n).z0 y).2.2.1.1 hy)) t g (fun i hi => (hB i).2.2 hi v hv) hg
  have hs := pieri_normalised_spec huq hP
  have h0 : (dg fun j : Fin n => ϖ ^ (0 : Fin n → ℤ) j) = 1 := by
    rw [← diagonalUnits_one₃]; congr 1
  have hr : twoRhoPairing (0 : Fin n → ℤ) = 0 := by simp [twoRhoPairing]
  simp only [h0, hr, map_one, mul_one, zpow_zero] at hs
  refine ⟨hs.1, fun l => ?_⟩
  have hq0 : (√(q v) : ℂ) ^ twoRhoPairing l ≠ 0 := by
    apply zpow_ne_zero
    have : 0 < √(q v) := Real.sqrt_pos.2 (by linarith [(hq k).1 v])
    exact_mod_cast this.ne'
  have := hs.2 l
  field_simp
  linear_combination this

end GeneralLinearForms.Proofs₂.ShintaniCoefficientFactorisation
