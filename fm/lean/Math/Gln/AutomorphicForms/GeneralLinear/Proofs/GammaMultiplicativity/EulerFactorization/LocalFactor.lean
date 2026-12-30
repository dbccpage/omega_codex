import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaEulerLocalFactor

theorem main : RamifiedFactorProductOverList := by
  intro k _ _ v ϖ t L η
  constructor
  · induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons, List.prod_cons, ih]
      by_cases h : x.1 = η
      · rw [List.filter_cons_of_pos (by simpa using h)]
        simp [characterInvGammaFactor, h]
      · rw [List.filter_cons_of_neg (by simpa using h)]
        simp [characterInvGammaFactor, h]
  · intro z
    induction L with
    | nil => simp
    | cons x L ih =>
      by_cases h : x.1 = η
      · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.count_cons, List.count_cons, ih]
        congr 1
        by_cases hz : x.2 = z
        · have : x = (η, z) := Prod.ext h hz
          simp [hz, this]
        · have : x ≠ (η, z) := fun e => hz (by rw [e])
          simp [hz, this]
      · rw [List.filter_cons_of_neg (by simpa using h), List.count_cons, ih]
        have : x ≠ (η, z) := fun e => h (by rw [e])
        simp [this]

end GeneralLinearForms.Proofs₂.GammaEulerLocalFactor
