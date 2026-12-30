import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.Trait
open Polynomial CharactersWithLocalConditions
noncomputable section
namespace DworkFamily.G
namespace GenericFieldAlgebraic

abbrev F0 : IntermediateField ℚ DworkFamily.Kb := IntermediateField.adjoin ℚ ({DworkFamily.tt} : Set DworkFamily.Kb)
abbrev A : IntermediateField F0 DworkFamily.Kb := algebraicClosure F0 DworkFamily.Kb

theorem qbar_isAlgebraic (x : Qb) : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x

theorem constantEmbedding_mem (x : Qb) : DworkFamily.kc x ∈ A := by
  rw [mem_algebraicClosure_iff]
  let f : Qb →+* DworkFamily.Kb := (algebraMap Qb[X] DworkFamily.Kb).comp C
  have h : IsAlgebraic ℚ (f.toRatAlgHom x) := (qbar_isAlgebraic x).algHom f.toRatAlgHom
  exact IsAlgebraic.tower_top (K := ℚ) F0 h

theorem tt_mem : DworkFamily.tt ∈ A := by
  rw [mem_algebraicClosure_iff]
  have h : DworkFamily.tt ∈ F0 := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  exact isAlgebraic_algebraMap (A := DworkFamily.Kb) (⟨DworkFamily.tt, h⟩ : F0)

theorem pol_mem (p : Qb[X]) : algebraMap Qb[X] DworkFamily.Kb p ∈ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact mul_mem (constantEmbedding_mem a) (pow_mem tt_mem n)

def φ : Qb[X] →+* A := (algebraMap Qb[X] DworkFamily.Kb).codRestrict A.toSubalgebra.toSubring pol_mem

theorem φ_val (p : Qb[X]) : algebraMap A DworkFamily.Kb (φ p) = algebraMap Qb[X] DworkFamily.Kb p := rfl

theorem φ_inj : Function.Injective φ := fun p q h =>
  PlaceValuationTrait.alg_inj (by rw [← φ_val, ← φ_val, h])

theorem alg_A (z : DworkFamily.Kb) : IsAlgebraic A z := by
  have := PlaceValuationTrait.isAlg (K := Qb)
  obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Qb[X]) z
  refine ⟨q.map φ, (Polynomial.map_ne_zero_iff φ_inj).2 hq0, ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap A DworkFamily.Kb).comp φ = algebraMap Qb[X] DworkFamily.Kb := RingHom.ext φ_val
  rw [this, ← aeval_def, hq]

end GenericFieldAlgebraic

theorem algebraic_over_function_field_holds : T.AlgebraicOverRatFuncField :=
  ⟨fun z => (GenericFieldAlgebraic.alg_A z).restrictScalars _⟩

end DworkFamily.G
