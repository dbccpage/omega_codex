import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesUnramifiedCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : St_ell → St_emb → PrincipalSeriesOfTrivialCharacters := by
  intro hell hemb k _ _ _ _ v ϖ t f α hL hα
  obtain ⟨ξ, F, hE⟩ := hell k v f α hα
  have hϖ1 : ‖(ϖ : v.adicCompletion k)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, hL.1, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)
  have hch : chL (α.map fun z => ((1 : CharactersOfLevelTrivialAt v ϖ t), z)) = chU v α := by
    funext i x
    simp only [chL, LocalZetaFunction.chX, List.map_map]
    have e1 : (α.map (Prod.snd ∘ fun z => ((1 : CharactersOfLevelTrivialAt v ϖ t), z))) = α := by simp [Function.comp_def]
    have e2 : ((α.map fun z => ((1 : CharactersOfLevelTrivialAt v ϖ t), z)).getD i (1, 1)).1 = 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases α[i]? <;> simp
    rw [e1, e2]; simp [cx]
  refine ⟨by rw [List.length_map]; exact hα.1, ?_, ξ, F, hE.cl, fun h0 => hE.ne (by rw [h0]; rfl), ⟨hch ▸ hE.ind, ⟨ϖ.val, ϖ.ne_zero, fun κ hκ g => ?_⟩, fun m hm => ?_⟩, fun m hm => ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact fun h0 => hα.2.1 (h0 ▸ hz)
  · refine hE.rt κ hκ.1 (fun a b hab => ?_) g
    have h1 := hκ.2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at h1
    exact Valued.toNormedField.norm_lt_one_iff.mp (lt_of_le_of_lt h1 hϖ1)
  · funext g
    have h1 := hemb k v f α ξ F hE m (fun g => congrFun hm g) g
    rw [LocalZetaFunction.aJ, act, Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring)]
    exact h1
  · funext g
    have h2 : ∀ g', (m.mapDomain fun x => g * x).sum (fun x a => a * ξ (g' * finitePlaceEmbedding v x)) = 0 := by
      intro g'
      rw [Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring)]
      have h3 := congrFun hm (g' * finitePlaceEmbedding v g)
      rw [LocalZetaFunction.aJ, act, Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring)] at h3
      simp only [map_mul, ← mul_assoc]
      exact h3
    have h4 := hE.rel _ h2
    rw [Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring)] at h4
    exact h4

end GeneralLinearForms.Proofs₂.PrincipalSeriesUnramifiedCase
