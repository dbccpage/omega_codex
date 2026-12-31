import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.FourierWhittakerExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.WhittakerExpansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierExpansionSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

theorem main : AdelicAnalysis.St_psi → ReductionTheory.St_mat → ReductionTheory.St_rep → MirabolicExpansion.St_co1 → MirabolicCoefficientProperties → St_exp1 → UnipotentCosetRowBijection → MirabolicFourierWhittakerExpansion := by
  intro _ hmat _ hco1 hcoC hexp hnq k _ _ _ m c Y Φ hc hY hΦ hQ hZ g hg hs
  have hup : ∀ γ : GL (Fin m) k, up m.le_succ (rat γ) = (rat (up m.le_succ γ) : G k (m + 1)) := fun γ =>
    (((hmat k (m + 1)).map _ (algebraMap k (Ad k))).2.1 m m.le_succ γ).symm
  simp only [hup] at hs ⊢
  have H := GeneralLinearForms.Proofs₂.FourierWhittakerExpansion.ind hmat hcoC hexp hnq k m c Y Φ hc hY hΦ hQ hZ m le_rfl g hg hs
  rw [(hco1 k (m + 1) c).top m Φ le_rfl] at H
  exact H.tsum_eq.symm

end GeneralLinearForms.Proofs₂.FourierExpansionSum
