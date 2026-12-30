import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.AlgebraicExtension

noncomputable section

namespace PadicSections
namespace G

open Polynomial

set_option linter.unusedSectionVars false

variable (F : Type) [Field F] [Fintype F]

abbrev RatFuncClosureConstants : Type := algebraicClosure F (RatFuncClosure F)

theorem transcendental_ratFuncClosureConstants : Transcendental (RatFuncClosureConstants F) (HE.ratFuncVariableInClosure (F := F)) := by
  have h0 : Transcendental F (HE.ratFuncVariableInClosure (F := F)) := by
    unfold HE.ratFuncVariableInClosure
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc F) (HE.Cl (RatFunc F))).injective]
    exact RatFunc.transcendental_X
  exact (Algebra.IsAlgebraic.transcendental_iff F (RatFuncClosureConstants F)).mp h0

def constRatFuncEmbedding : RatFunc (RatFuncClosureConstants F) →ₐ[RatFuncClosureConstants F] RatFuncClosure F :=
  (IntermediateField.val _).comp
    (RatFunc.algEquivOfTranscendental (HE.ratFuncVariableInClosure (F := F)) (transcendental_ratFuncClosureConstants F)).toAlgHom

theorem constRatFuncEmbedding_pol (g : (RatFuncClosureConstants F)[X]) :
    constRatFuncEmbedding F (algebraMap _ (RatFunc (RatFuncClosureConstants F)) g) = aeval (HE.ratFuncVariableInClosure (F := F)) g := by
  show ((RatFunc.algEquivOfTranscendental (HE.ratFuncVariableInClosure (F := F)) (transcendental_ratFuncClosureConstants F)
    (algebraMap _ (RatFunc (RatFuncClosureConstants F)) g) : _) : RatFuncClosure F) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  exact (Polynomial.aeval_algHom_apply (IntermediateField.val _) _ g).symm

theorem constRatFuncEmbedding_X : constRatFuncEmbedding F RatFunc.X = HE.ratFuncVariableInClosure (F := F) := by
  simp [constRatFuncEmbedding]

theorem exists_constRatFuncEmbedding_eq_algebraMap (a : RatFunc F) :
    ∃ b : RatFunc (RatFuncClosureConstants F), constRatFuncEmbedding F b = algebraMap (RatFunc F) (RatFuncClosure F) a := by
  have hq : ∀ q : F[X], algebraMap (RatFunc F) (RatFuncClosure F) (algebraMap F[X] (RatFunc F) q) =
      aeval (HE.ratFuncVariableInClosure (F := F)) q := by
    intro q
    rw [HE.ratFuncVariableInClosure, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  refine ⟨algebraMap _ (RatFunc (RatFuncClosureConstants F)) (a.num.map (algebraMap F (RatFuncClosureConstants F))) /
    algebraMap _ (RatFunc (RatFuncClosureConstants F)) (a.denom.map (algebraMap F (RatFuncClosureConstants F))), ?_⟩
  rw [map_div₀, constRatFuncEmbedding_pol, constRatFuncEmbedding_pol, Polynomial.aeval_map_algebraMap,
    Polynomial.aeval_map_algebraMap, ← hq, ← hq, ← map_div₀, RatFunc.num_div_denom]

theorem ratFuncClosure_alg :
    letI : Algebra (RatFunc (RatFuncClosureConstants F)) (RatFuncClosure F) := (constRatFuncEmbedding F).toRingHom.toAlgebra
    Algebra.IsAlgebraic (RatFunc (RatFuncClosureConstants F)) (RatFuncClosure F) := by
  letI : Algebra (RatFunc (RatFuncClosureConstants F)) (RatFuncClosure F) := (constRatFuncEmbedding F).toRingHom.toAlgebra
  refine ⟨fun y => ?_⟩
  obtain ⟨p, hp0, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc F) y
  set q := p.map (algebraMap (RatFunc F) (RatFuncClosure F)) with hqd
  have hl : q ∈ Polynomial.lifts (constRatFuncEmbedding F).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [hqd, Polynomial.coeff_map]
    obtain ⟨b, hb⟩ := exists_constRatFuncEmbedding_eq_algebraMap F (p.coeff n)
    exact ⟨b, hb⟩
  obtain ⟨p', hp'⟩ := (Polynomial.lifts_iff_set_range q).mp hl
  have hq0 : q ≠ 0 := by
    rw [hqd]
    exact (Polynomial.map_ne_zero_iff (algebraMap (RatFunc F) (RatFuncClosure F)).injective).mpr hp0
  refine ⟨p', fun h => hq0 (by rw [← hp', h, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  change (p'.map (constRatFuncEmbedding F).toRingHom).eval y = 0
  rw [hp', hqd, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hpy

theorem algebraMap_mem_valuationSubring_ratFuncClosure (w : ValuationSubring (RatFuncClosure F)) (c : F) : algebraMap F (RatFuncClosure F) c ∈ w := by
  refine mem_valuationSubring_of_isIntegral₁₁ (R := ℤ) w (fun r => by simp) _ ?_
  refine ⟨X ^ Fintype.card F - X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    refine Polynomial.degree_X_le.trans_lt ?_
    exact_mod_cast Fintype.one_lt_card
  · simp [← map_pow, FiniteField.pow_card]

theorem constants_mem_valuationSubring (w : ValuationSubring (RatFuncClosure F)) (c : RatFuncClosureConstants F) :
    (c : RatFuncClosure F) ∈ w :=
  mem_valuationSubring_of_isIntegral₁₁ (R := F) w (algebraMap_mem_valuationSubring_ratFuncClosure F w) _
    ((mem_algebraicClosure_iff.mp c.2).isIntegral)

end G
end PadicSections
