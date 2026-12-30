import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.Means

open NumberField IsDedekindDomain RamanujanSelberg Filter Topology Set
open scoped Classical NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerMeanValueSecond
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.PrimePowerMeans

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → ConvergentSeriesMeanZero → PrimePowerMeanOfSummable := by
  intro hq hd F _ _ S g hs
  have h2 : ∀ v : Pl F, 2 ≤ q v := (hq F).1
  unfold M1
  apply hd
  · intro p
    exact one_lt_pow₀ (by linarith [h2 p.1]) p.2.pos.ne'
  · refine hs.congr fun p => ?_
    unfold lw
    by_cases hp : p.1 ∈ S
    · simp [hp]
    · have hl : 0 ≤ Real.log (q p.1) := Real.log_nonneg (by linarith [h2 p.1])
      simp [hp, abs_of_nonneg hl, mul_comm]

end GeneralLinearForms.Proofs₂.PrimePowerMeanValueSecond
