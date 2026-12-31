import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_cut
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

theorem main : ConverseTheoremPreliminaries.St_base → PoincareParseval.St_cut := by
  intro B k _ _ m D A t hD ht hA
  have C := B.cmp k m
  have hj : ∀ (v : Pl k), v ≠ D.u₂ → ∀ (g : G k m) x, gv D.u₂ (g * finitePlaceEmbedding v x) = gv D.u₂ g := fun v hv g x => by
    rw [map_mul, (C.jF v x).2.2 _ hv.symm, mul_one]
  refine ⟨cut_cont B _ ht hA.cont, fun y g hy => ?_, ?_, fun hm u x g hx => ?_, fun x hx d h1 h2 y => ?_, bd_of B hA.cont hA.ne hA.cn⟩
  · unfold unipotentSaturationCutoff
    rw [map_mul, unipotent_mul_mem_unipotentSaturation_iff (B.mat _ m) _ (unipotent_localComponent₆ _ hy), hA.ne y g hy]
    split_ifs <;> simp
  · obtain ⟨Ω, h1, h2⟩ := hA.cn
    refine ⟨Ω, h1, fun g hg => h2 g fun h => hg ?_⟩
    simp [unipotentSaturationCutoff, h]
  · unfold unipotentSaturationCutoff
    rw [hj _ hD.2.1, hA.t0 hm u x g hx]
    split_ifs <;> simp
  · unfold unipotentSaturationCutoff
    rw [hj _ hD.2.2.1, hA.t1 x hx d h1 h2 y]
    split_ifs <;> simp

end GeneralLinearForms.Proofs₂.PoincareParseval_cut
