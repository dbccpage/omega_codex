import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingTotallyRealBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

theorem main : WhittakerRays.St_half → WhittakerExponentBound.SatakeModulusExponentNonneg → WhittakerExponentBound.St_r1 → WhittakerExponentBound.St_dbl → WhittakerRays.TotallyRealWhittakerExponentBound := by
  intro hh hb0 hr1 hd k _ _ _ _ v hP hdeg f δ α hb hr
  have step : ∀ j : ℕ, IsWhittakerExponentBound k ((1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro f' δ' u α' hb' hr'
      have h1 := hh k u f' α' hr'
      have h2 := hb0 k f' δ' hb'
      simp only [zero_add, pow_one]
      linarith
    | succ j ih =>
      intro f' δ' u α' hb' hr'
      have hE : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
      have e : (1 / 2 : ℝ) ^ (j + 1 + 1) = (1 / 2 : ℝ) ^ (j + 1) / 2 := by rw [pow_succ]; ring
      rw [e]
      by_cases h1 : f'.n = 1
      · have := hr1 k u f' α' h1 hr'
        have h2 := hb0 k f' δ' hb'
        linarith
      · have hpos := f'.pos
        have := hd k hP hdeg _ hE ih u f' δ' α' (by omega) hb' hr'
        linarith
  by_contra hlt
  have hx : 0 < ht v α - δ := by linarith [not_le.1 hlt]
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := step j f δ v α hb hr
  have h2 : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]; have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith
  linarith

end GeneralLinearForms.Proofs₂.DoublingTotallyRealBound
