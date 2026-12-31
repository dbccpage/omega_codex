import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational

noncomputable section

namespace PadicSections
namespace G
namespace FixedFieldFunctionField

open B IntermediateField

variable {k N : Type} [Field k] [Field N] [Algebra k N]

theorem fd (H : Subgroup (N ≃ₐ[k] N)) [Finite H] : FiniteDimensional (fixedField H) N := by
  change FiniteDimensional (FixedPoints.subfield H N) N
  infer_instance

theorem funField (H : Subgroup (N ≃ₐ[k] N)) [Finite H] (hF : IsFunField k N) :
    IsFunField k (fixedField H) := by
  set L := fixedField H
  have := fd H
  have htr : ∃ t : L, Transcendental k t := by
    by_contra hc
    push Not at hc
    obtain ⟨-, ⟨x, hx, -⟩, -⟩ := hF
    have : Algebra.IsAlgebraic k L := ⟨fun a => by simpa [Transcendental] using hc a⟩
    have : Algebra.IsAlgebraic L N := Algebra.IsAlgebraic.of_finite L N
    have : Algebra.IsAlgebraic k N := Algebra.IsAlgebraic.trans k L N
    exact hx (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨t, ht⟩ := htr
  have htN : Transcendental k (t : N) :=
    (transcendental_algebraMap_iff (algebraMap L N).injective).2 ht
  have htrdeg : Algebra.trdeg k L ≤ 1 := by
    rw [← KummerReductionSourceData.trdeg_eq_one_of_isFunField₂ hF]
    exact trdeg_le_of_injective (IsScalarTower.toAlgHom k L N) (algebraMap L N).injective
  have hb : IsTranscendenceBasis k ![t] := by
    apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      (algebraicIndependent_iff_transcendental.mpr ht)
    simpa using htrdeg
  have halg := hb.isAlgebraic_field
  rw [show Set.range ![t] = {t} by simp] at halg
  refine ⟨?_, ⟨t, ht, halg⟩, ?_⟩
  · classical
    rw [fg_top_iff, essFiniteType_iff]
    have hK0 : adjoin k {(t : N)} ≤ L := by
      rw [adjoin_le_iff, Set.singleton_subset_iff]; exact t.2
    have : FiniteDimensional (adjoin k {(t : N)}) N := KummerReductionSourceData.finiteDimensional_adjoin_of_transcendental₃ hF _ htN
    obtain ⟨s, hs⟩ := fg_of_noetherian (extendScalars hK0)
    refine ⟨insert (t : N) s, ?_⟩
    have h1 := adjoin_adjoin_left k ({(t : N)} : Set N) (s : Set N)
    rw [Finset.coe_insert, Set.insert_eq, ← h1, hs]
    rfl
  · intro a ha
    have ha' : IsAlgebraic k (a : N) := ha.algHom (IsScalarTower.toAlgHom k L N)
    obtain ⟨c, hc⟩ := hF.2.2 _ ha'
    exact ⟨c, Subtype.ext hc⟩

end FixedFieldFunctionField
end G
end PadicSections
