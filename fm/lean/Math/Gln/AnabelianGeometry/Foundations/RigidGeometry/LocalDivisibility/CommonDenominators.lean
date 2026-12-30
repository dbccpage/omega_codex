import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.SimpleRoots
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.EvaluationMap
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace SimpleExtensionCommonDenominator
open GeneratorRootEvaluation SeriesEvaluationValue

theorem denom {κ Fb : Type} [Field κ] [Field Fb] [Algebra κ Fb] (t : Fb) (c : ℕ → Fb) (hc : ∀ i, c i ∈ κ⟮t⟯) :
    ∀ N : ℕ, ∃ d : κ[X], aeval t d ≠ 0 ∧ ∀ i < N, ∃ p : κ[X], aeval t d * c i = aeval t p := by
  intro N
  induction N with
  | zero => exact ⟨1, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨d, hd, hp⟩ := ih
    obtain ⟨r0, s0, hrs⟩ := (mem_adjoin_simple_iff κ (c N)).1 (hc N)
    by_cases hs : aeval t s0 = 0
    · refine ⟨d, hd, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hp i hi
      · exact ⟨0, by rw [hrs, hs, div_zero, mul_zero, map_zero]⟩
    · refine ⟨d * s0, by rw [map_mul]; exact mul_ne_zero hd hs, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · obtain ⟨p, hp'⟩ := hp i hi
        exact ⟨s0 * p, by rw [map_mul, map_mul, mul_comm (aeval t d), mul_assoc, hp']⟩
      · exact ⟨d * r0, by rw [map_mul, map_mul, hrs, mul_assoc, mul_div_cancel₀ _ hs]⟩
end SimpleExtensionCommonDenominator
end PadicSections.G.LocalCurveModels
