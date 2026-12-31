import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.FiniteSupport

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaOffPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.WeightSupportFiniteClasses (loc_o core)

theorem main : ConverseTheoremPreliminaries.St_base → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.ExistsLocalLevelsAndUniformisers → GeneralLinearForms.LevelCuts.St_znS := by
  intro B hiw hlv k _ _ m S c a₁ M ha hM
  obtain ⟨δ, ϖ, hL⟩ := hlv k
  obtain ⟨C, hC, hs⟩ := ha.cpt
  obtain ⟨s, -, hcov⟩ := hC.elim_nhds_subcover (fun o => {g : G k m | Near Set.univ (1 / 2) M (o⁻¹ * g)}) fun o _ => GeneralLinearForms.Proofs₂.OpenFinitePart.nb (B.cmp k m) M o
  choose T K p1 p2 p3 p4 using loc_o (m := m) B hiw ϖ (fun v => (hL v).2) S
  refine ⟨s.card, fun j => T (s.equivFin.symm j).val, fun j => K (s.equivFin.symm j).val, fun j i => p1 _ i, fun j => ⟨p2 _, ?_, fun v hv => p4 _ v (by simpa using hv)⟩, fun z hz0 hz hNK => ?_⟩
  · rw [map_mul, GeneralLinearForms.Proofs₂.QuotientMeasureTorusModulus.infComponent_diagonalGL_of_infPart_eq_one _ (p1 _), GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition.nr0 (p2 _), one_mul]
  obtain ⟨y₀, x, hxC, hy₀, e⟩ := hs z hz
  obtain ⟨o, ho, hx⟩ := Set.mem_iUnion₂.1 (hcov hxC)
  obtain ⟨y, σ, q1, q2, q3, q4⟩ := core B S M hM (p1 o) (p2 o) (p3 o) (p4 o) hx hy₀ e hz0 hNK
  refine ⟨s.equivFin ⟨o, ho⟩, y, σ, q1, q2, q3, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact q4

end GeneralLinearForms.Proofs₂.IwasawaOffPlaces
