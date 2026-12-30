import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.Shear

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingProductAverage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_uni uni_add uni_val)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of avg_smul)
open GeneralLinearForms.Proofs₂.UnfoldingShear

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem avg_const (ha : St_avg) (ι : Type) [Fintype ι] (C : ℂ) : avg (fun _ : ι → Ad k => C) = C := by
  unfold avg
  have := (ha k ι).prob
  rw [integral_const]; simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → UnipotentColumnIdentities → RadicalCoefficientEquivariant := by
  intro _ _ hp ha hm _ k _ _ _ i l c F
  have hψ := ps_of hp k
  refine ⟨fun cF iF => ⟨fun X h => ?_, ?_⟩, fun hE => ?_⟩
  · unfold PiU
    change avg (fun Y : Blk (i + l) l → Ad k => F (uni Y * (uni X * h)) * conj (psi (algebraMap k _ c * su Y))) =
      psi (algebraMap k _ c * su X) * avg fun Y : Blk (i + l) l → Ad k => F (uni Y * h) * conj (psi (algebraMap k _ c * su Y))
    rw [← (ha k _).shift _ X (by simpa using cont_G hψ c cF 1 h) (per_G hψ hm c iF h), ← avg_smul]
    congr 1; funext Y
    change F (uni Y * (uni X * h)) * conj (psi (algebraMap k _ c * su Y)) = psi (algebraMap k _ c * su X) * (F (uni (Y + X) * h) * conj (psi (algebraMap k _ c * su (Y + X))))
    rw [uni_add, superdiagonalEntry_add hm, mul_add, hψ.add, map_mul, mul_assoc (uni Y)]
    have := hψ.conj (algebraMap k _ c * su X)
    linear_combination (-(F (uni Y * (uni X * h)) * conj (psi (algebraMap k _ c * su Y)))) * this
  · refine (ha k _).cont (G k (i + l)) (fun h X => F (uni X * h) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))) ?_
    exact (cF.comp ((cont_uni.comp continuous_snd).mul continuous_fst)).mul (continuous_conj.comp (hψ.cont.comp (continuous_const.mul (continuous_superdiagonalEntry.comp continuous_snd))))
  · funext h
    unfold PiU
    have : (fun X : Blk (i + l) l → Ad k => F (uni X * h) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))) = fun _ => F h := by
      funext X
      rw [hE X h]
      have := hψ.conj (algebraMap k _ c * sup 0 (uni X : G k (i + l)))
      linear_combination (F h) * this
    rw [this, avg_const ha]

end GeneralLinearForms.Proofs₂.UnfoldingProductAverage
