import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongElementIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.ResidueCardinality
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.SuperdiagonalMap
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.FinitePlaceLocalConstancy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂

theorem uniform_local_constancy {E : Type} [NormedAddCommGroup E] (Ψ : E → ℂ) (h1 : IsLocallyConstant Ψ) (h2 : HasCompactSupport Ψ) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 ≤ R ∧ (∀ x x', ‖x - x'‖ < δ → Ψ x = Ψ x') ∧ ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := h2.isCompact.isBounded.exists_norm_le
  obtain ⟨δ, hδ, hl⟩ := lebesgue_number_lemma_of_metric (c := fun x : E => {y | Ψ y = Ψ x}) h2.isCompact
    (fun x => h1.isOpen_fiber _) (fun x _ => Set.mem_iUnion.2 ⟨x, rfl⟩)
  have key : ∀ x x', x ∈ tsupport Ψ → ‖x - x'‖ < δ → Ψ x = Ψ x' := by
    intro x x' hx hd
    obtain ⟨i, hi⟩ := hl x hx
    have a1 : Ψ x = Ψ i := hi (Metric.mem_ball_self hδ)
    have a2 : Ψ x' = Ψ i := hi (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hd)
    rw [a1, a2]
  refine ⟨δ, max R 0, hδ, le_max_right _ _, fun x x' hd => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ tsupport Ψ
    · exact key x x' hx hd
    · by_cases hx' : x' ∈ tsupport Ψ
      · exact (key x' x hx' (by rw [norm_sub_rev]; exact hd)).symm
      · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx']
  · exact (hR x (subset_tsupport _ hx)).trans (le_max_left _ _)

end GeneralLinearForms.GodementJacquet.FinitePlaceLocalConstancy
