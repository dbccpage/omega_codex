import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part10

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Cardinal Polynomial

private theorem cardinalMk_ratFunc_rat_le_aleph0 : #(RatFunc ℚ) ≤ ℵ₀ := by
  have hs : Function.Surjective (fun pq : ℚ[X] × ℚ[X] =>
      (algebraMap ℚ[X] (RatFunc ℚ) pq.1) / algebraMap ℚ[X] (RatFunc ℚ) pq.2) := by
    intro x
    exact ⟨(x.num, x.denom), RatFunc.num_div_denom x⟩
  have hP : Countable ℚ[X] := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  exact (Cardinal.mk_le_of_surjective hs).trans Cardinal.mk_le_aleph0

private theorem countable_Om : Countable RatFuncClosure₂ := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (RatFunc ℚ) RatFuncClosure₂).trans
    (max_le cardinalMk_ratFunc_rat_le_aleph0 le_rfl)

theorem fieldIsoExtension_holds : FieldIsoExtension := by
  refine ⟨fun K _ _ ι σ => ?_, countable_Om⟩
  have hC : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_extending_of_cardinalMk_eq hC rfl ι σ
  exact ⟨τ, hτ⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
