import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem algebraMap_ratFunc_mem_subfield (S : Subfield RatFuncClosure₂) (ht : tt ∈ S) (r : RatFunc ℚ) :
    algebraMap (RatFunc ℚ) RatFuncClosure₂ r ∈ S := by
  let T : Subfield (RatFunc ℚ) := S.comap (algebraMap (RatFunc ℚ) RatFuncClosure₂)
  have hX : RatFunc.X ∈ T := ht
  have hp : ∀ p : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) p ∈ T := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      have : algebraMap ℚ[X] (RatFunc ℚ) (C a) = (a : RatFunc ℚ) :=
        eq_ratCast ((algebraMap ℚ[X] (RatFunc ℚ)).comp C) a
      rw [this]
      exact SubfieldClass.ratCast_mem T a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact mul_mem h hX
  have : r ∈ T := by
    rw [← RatFunc.num_div_denom r]
    exact div_mem (hp _) (hp _)
  exact this

theorem fixedElementQuotientFact1_holds : FixedElementQuotientFact1 := by
  intro h w v hw hv
  have hwS : w ∈ IntermediateField.adjoin Qb {w} := IntermediateField.mem_adjoin_simple_self Qb w
  have ht : tt ∈ IntermediateField.adjoin Qb {w} := by
    rw [← hw]
    exact IntermediateField.algebra_adjoin_le_adjoin Qb {w} (aeval_mem_adjoin_singleton Qb w)
  let K : IntermediateField (RatFunc ℚ) RatFuncClosure₂ :=
    (IntermediateField.adjoin Qb {w}).toSubfield.toIntermediateField (algebraMap_ratFunc_mem_subfield _ ht)
  haveI : IsGalois (RatFunc ℚ) RatFuncClosure₂ := {}
  have : v ∈ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact hv ⟨f, fun c => hf _ ((IntermediateField.adjoin Qb {w}).algebraMap_mem c)⟩ (hf w hwS)
  exact this

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
