import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellGeneration
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WhittakerRays GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SymmetricFunctions

theorem act_act {H : Type} [Group H] (μ m : H →₀ ℂ) (φ : H → ℂ) : act μ (act m φ) = act (μ.sum fun y c => m.sum fun x d => Finsupp.single (y * x) (c * d)) φ := by
  funext g
  have lin : ∀ ν : H →₀ ℂ, act ν φ g = Finsupp.linearCombination ℂ (fun y => φ (g * y)) ν := fun ν => by
    simp [act, Finsupp.linearCombination_apply]
  rw [lin, map_finsuppSum]
  unfold act
  refine Finsupp.sum_congr fun y _ => ?_
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.linearCombination_single, smul_eq_mul, mul_assoc g y x]; ring

theorem main : UnipotentSubgroupsCompact → St_e0 → GenerationByOpenCellTranslates → PrincipalSeriesLevelGeneration → SmoothPrincipalSeriesGeneration := by
  intro hnrE he0 hgenU hgenK k _ _ v n t₁ t χ F ht₁ ht₁1 ht hM h1 hInd hLj
  have spec : ∃ U : Subgroup (GL (Fin n) (v.adicCompletion k)), IsUnipotentCongruenceSubgroup v t₁ U ∧ OpenCellSection v χ U (E0 v t₁ χ) := by
    obtain ⟨U, hU, hUc⟩ := (hnrE k v n).2 t₁ ht₁1.le
    obtain ⟨F₀, hsup, hind, hone⟩ := (he0 k v n χ U hM fun y hy => ((hU y).1 hy).1).1
    have : ∃ F : GL (Fin n) (v.adicCompletion k) → ℂ, ∃ U, IsUnipotentCongruenceSubgroup v t₁ U ∧ OpenCellSection v χ U F :=
      ⟨F₀, U, hU, ⟨hind, ⟨fun y hy => ((hU y).1 hy).1, hUc, t₁, ht₁, fun y hy h => (hU y).2 ⟨hy, h⟩⟩, hone, hsup⟩⟩
    exact Classical.epsilon_spec this
  obtain ⟨U, -, hCT⟩ := spec
  obtain ⟨t', ht'0, ht'1, ht't, ht't₁⟩ : ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ < 1 ∧ ‖t'‖ ≤ ‖t‖ ∧ ‖t'‖ ≤ ‖t₁‖ := by
    by_cases h : ‖t₁‖ ≤ ‖t‖
    · exact ⟨t₁, ht₁, ht₁1, h, le_refl _⟩
    · push_neg at h
      exact ⟨t, ht, lt_trans h ht₁1, le_refl _, h.le⟩
  have h1' : IsTrivialOnOneUnits v t' χ := fun i x hx => h1 i x (le_trans hx ht't₁)
  have hLj' : HasLevelAlong v (MonoidHom.id _) t' F := fun κ hκ g => hLj κ ⟨hκ.1, fun a b => le_trans (hκ.2 a b) ht't⟩ g
  obtain ⟨μ, hμ⟩ := hgenK k v n t' χ F ht'0 ht'1 hM h1' hInd hLj'
  obtain ⟨m, hm⟩ := hgenU k v n t' χ U (E0 v t₁ χ) ht'0 ht'1 hM h1' hCT
  exact ⟨_, by rw [hμ, hm, act_act]⟩

end GeneralLinearForms.Proofs₂.BigCellGeneration
