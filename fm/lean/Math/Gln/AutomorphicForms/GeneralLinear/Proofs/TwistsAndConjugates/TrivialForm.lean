import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TrivialCuspForm₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.TwistsAndConjugates

theorem cusp_one (k : Type) [Field k] [NumberField k] : IsCuspForm (fun _ : G k 1 => (1 : ℂ)) where
  cont := continuous_const
  inv _ _ := rfl
  cen _ := ⟨1, fun _ => by simp⟩
  bdd := ⟨1, fun _ => by simp⟩
  cusp i hi hin := by omega
  ne := by
    intro h
    have := congrFun h 1
    simp at this

theorem main : UniformiserAndDetCompatibility → St_one := by
  intro hp k _ _
  refine ⟨⟨1, one_pos, fun _ => 1, cusp_one k⟩, fun v => ⟨rfl, fun _ _ _ => rfl, fun ϖ _ i hi g => ?_⟩⟩
  have h6 := (hp k 1 v).2.2.2.2.2 (fun _ : G k 1 => (1 : ℂ)) ϖ (fun _ _ _ => rfl) g
  interval_cases i
  · rw [h6.2]; simp [Multiset.esymm]
  · rw [h6.1]; simp [Multiset.esymm, Multiset.powersetCard_one]

end GeneralLinearForms.Proofs₂.TrivialCuspForm₂
