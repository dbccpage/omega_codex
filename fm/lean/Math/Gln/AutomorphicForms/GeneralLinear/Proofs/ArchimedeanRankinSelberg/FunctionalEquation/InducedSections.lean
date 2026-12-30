import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : St_up → PrincipalSeriesConsTransformation → PrincipalSeriesModerateGrowth → RankZeroWeakEquation → RankOneCharacterWeakEquation → PrincipalSeriesWeakEquation := by
  intro hup hiir hiig hg0 hg1 𝕜 _ _ _ μ hμ n
  induction n with
  | zero =>
    intro L hL f _
    have : L = [] := List.length_eq_zero_iff.mp hL
    subst this
    exact hg0 𝕜 μ hμ f
  | succ l ih =>
    have e : l + 1 = 1 + l := by omega
    rw [e]
    intro L hL f hf
    cases L with
    | nil => simp at hL; omega
    | cons x L' =>
      have hL' : L'.length = l := by simp at hL; omega
      obtain ⟨a1, a2, a3⟩ := hiir 𝕜 l x L' f hf
      have := hup 𝕜 μ hμ 1 l [x] L' f (hiig 𝕜 _ _ f hf) a1 ?_ ?_
      · simpa using this
      · intro m₂ g
        have : (fun m₁ : GL (Fin 1) 𝕜 => f (bl m₁ m₂ * g) * mp m₁.val.det (-(l : ℂ) / 2)) = fun t => f (bl 1 m₂ * g) * ch x (dt t) := by
          funext t; exact a2 t m₂ g
        rw [this]
        exact hg1 𝕜 μ hμ x _
      · intro m₁ g
        exact ih L' hL' _ (a3 m₁ g)

end GeneralLinearForms.Proofs₂.InducedSections
