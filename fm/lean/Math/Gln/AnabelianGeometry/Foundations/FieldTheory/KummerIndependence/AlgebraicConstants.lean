import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.ExponentDivisibility
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE Polynomial

variable {F : Type} [Field F]

abbrev AlgebraicConstantsRatFuncClosure (F : Type) [Field F] : IntermediateField F (Cl (RatFunc F)) :=
  algebraicClosure F (Cl (RatFunc F))

theorem transcendental_zz₂ : Transcendental F (ratFuncVariableInClosure (F := F)) := by
  unfold ratFuncVariableInClosure
  rw [transcendental_algebraMap_iff (algebraMap (RatFunc F) (Cl (RatFunc F))).injective]
  exact RatFunc.transcendental_X

theorem transcendental_zz_algebraicConstants : Transcendental (AlgebraicConstantsRatFuncClosure F) (ratFuncVariableInClosure (F := F)) :=
  transcendental_zz₂.extendScalars _

theorem algebraicConstant_of_mem_kSet (p : ℕ) [hp : Fact p.Prime] {x : Cl (RatFunc F)}
    (hx : x ∈ kSet (K := RatFunc F) p) : x ∈ AlgebraicConstantsRatFuncClosure F := by
  obtain ⟨n, hn, hxn⟩ := hx
  rw [mem_algebraicClosure_iff]
  exact ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_pow_sub_X_ne_zero F (by omega) hp.out.one_lt,
    by simp [hxn]⟩

theorem polynomial_mem_adjoin_constants (P : F[X]) :
    algebraMap (RatFunc F) (Cl (RatFunc F)) (algebraMap F[X] (RatFunc F) P) ∈
      IntermediateField.adjoin (AlgebraicConstantsRatFuncClosure F) {ratFuncVariableInClosure (F := F)} := by
  have h : algebraMap (RatFunc F) (Cl (RatFunc F)) (algebraMap F[X] (RatFunc F) P) =
      aeval (ratFuncVariableInClosure (F := F)) (P.map (algebraMap F (AlgebraicConstantsRatFuncClosure F))) := by
    rw [aeval_map_algebraMap, ratFuncVariableInClosure, aeval_algebraMap_apply, ← RatFunc.algebraMap_X,
      aeval_algebraMap_apply, aeval_X_left_apply]
  rw [h, IntermediateField.mem_adjoin_simple_iff]
  exact ⟨P.map (algebraMap F (AlgebraicConstantsRatFuncClosure F)), 1, by simp⟩

theorem ratFunc_mem_adjoin_constants (r : RatFunc F) :
    algebraMap (RatFunc F) (Cl (RatFunc F)) r ∈
      IntermediateField.adjoin (AlgebraicConstantsRatFuncClosure F) {ratFuncVariableInClosure (F := F)} := by
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact div_mem (polynomial_mem_adjoin_constants _) (polynomial_mem_adjoin_constants _)

theorem mem_adjoin_constants_of_mem_kz (p : ℕ) [Fact p.Prime] {x : Cl (RatFunc F)} (hx : x ∈ kz (F := F) p) :
    x ∈ IntermediateField.adjoin (AlgebraicConstantsRatFuncClosure F) {ratFuncVariableInClosure (F := F)} := by
  have hle : (kz (F := F) p).toSubfield ≤
      (IntermediateField.adjoin (AlgebraicConstantsRatFuncClosure F) {ratFuncVariableInClosure (F := F)}).toSubfield := by
    rw [kz, IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨r, rfl⟩
      exact ratFunc_mem_adjoin_constants r
    · intro y hy
      exact IntermediateField.algebraMap_mem _ (⟨y, algebraicConstant_of_mem_kSet p hy⟩ : AlgebraicConstantsRatFuncClosure F)
  exact hle hx

end SUnitExceptionalSet
end G
end PadicSections
