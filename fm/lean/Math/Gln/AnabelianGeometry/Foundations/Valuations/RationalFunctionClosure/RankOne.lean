import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.Constants
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

set_option synthInstance.maxHeartbeats 200000 in
theorem ratFuncClosure_valuationSubring_rank_one (F : Type) [Field F] [Fintype F] (w : ValuationSubring (RatFuncClosure F))
    (hw : w ≠ ⊤) : IsClosedEquicharRankOneValuedField (RatFuncClosure F) w ∧
    ∃ e : IsLocalRing.ResidueField w ≃+* AlgebraicClosure F,
      ∀ (c : F) (hc : algebraMap F (RatFuncClosure F) c ∈ w),
        e (IsLocalRing.residue w ⟨_, hc⟩) = algebraMap F (AlgebraicClosure F) c := by
  letI : Algebra (RatFunc (RatFuncClosureConstants F)) (RatFuncClosure F) := (constRatFuncEmbedding F).toRingHom.toAlgebra
  haveI : IsScalarTower (RatFuncClosureConstants F) (RatFunc (RatFuncClosureConstants F)) (RatFuncClosure F) :=
    IsScalarTower.of_algebraMap_eq (fun c => ((constRatFuncEmbedding F).commutes c).symm)
  have hal := ratFuncClosure_alg F
  have hk : IsAlgClosed (RatFuncClosureConstants F) := IsAlgClosure.isAlgClosed F
  have hL : IsFunField (RatFuncClosureConstants F) (RatFunc (RatFuncClosureConstants F)) := RatFuncLinearPrimes.isFunField
  have hA : IsAlgClosed (RatFuncClosure F) := inferInstance
  let z : HPlace (RatFuncClosureConstants F) (RatFunc (RatFuncClosureConstants F)) :=
    ⟨w.comap (algebraMap (RatFunc (RatFuncClosureConstants F)) (RatFuncClosure F)), fun c => by
      show algebraMap (RatFunc (RatFuncClosureConstants F)) (RatFuncClosure F)
        (algebraMap (RatFuncClosureConstants F) (RatFunc (RatFuncClosureConstants F)) c) ∈ w
      rw [← IsScalarTower.algebraMap_apply]
      exact constants_mem_valuationSubring F w c, fun h => hw (by
        apply valuationSubring_eq_top_of_base_mem (L := RatFunc (RatFuncClosureConstants F)) w
        intro r
        have hr : r ∈ w.comap (algebraMap (RatFunc (RatFuncClosureConstants F)) (RatFuncClosure F)) := by
          rw [h]; exact ValuationSubring.mem_top r
        exact hr)⟩
  obtain ⟨hset, -, hres⟩ := rank_one_over_place (RatFuncClosureConstants F) (RatFunc (RatFuncClosureConstants F)) (RatFuncClosure F)
    hk hL hA hal w z rfl
  refine ⟨hset, ?_⟩
  let fF : F →+* w := (algebraMap F (RatFuncClosure F)).codRestrict w (algebraMap_mem_valuationSubring_ratFuncClosure F w)
  letI : Algebra F (IsLocalRing.ResidueField w) := ((IsLocalRing.residue w).comp fF).toAlgebra
  haveI : IsAlgClosed (IsLocalRing.ResidueField w) := hset.2.2.1
  have hfF : (algebraMap w (RatFuncClosure F)).comp fF = algebraMap F (RatFuncClosure F) := by ext; rfl
  haveI : Algebra.IsAlgebraic F (IsLocalRing.ResidueField w) := ⟨fun b => by
    obtain ⟨c, h, rfl⟩ := hres b
    obtain ⟨p, hp0, hp⟩ := mem_algebraicClosure_iff.mp c.2
    refine ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_def]
    change p.eval₂ ((IsLocalRing.residue w).comp fF) _ = 0
    rw [← Polynomial.hom_eval₂]
    have h0 : p.eval₂ fF ⟨algebraMap (RatFuncClosureConstants F) (RatFuncClosure F) c, h⟩ = 0 := by
      apply IsFractionRing.injective w (RatFuncClosure F)
      rw [Polynomial.hom_eval₂, hfF, map_zero]
      rw [Polynomial.aeval_def] at hp
      exact hp
    rw [h0, map_zero]⟩
  haveI : IsAlgClosure F (IsLocalRing.ResidueField w) := ⟨inferInstance, inferInstance⟩
  let e := IsAlgClosure.equiv F (IsLocalRing.ResidueField w) (AlgebraicClosure F)
  refine ⟨e.toRingEquiv, fun c hc => ?_⟩
  have h1 : IsLocalRing.residue w ⟨_, hc⟩ = algebraMap F (IsLocalRing.ResidueField w) c := rfl
  rw [h1]
  exact e.commutes c

end G
end PadicSections
