import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.DicksonMonic
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.NoRationalRoot
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Irreducible

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

theorem exists_dicksonCurve_fibre (F : Type) [Field F] [Fintype F] [CharP F 2] (a₀ : AlgebraicClosure F) :
    ∃ (C₀ : Type) (_ : Field C₀) (_ : Algebra (AlgebraicClosure F) C₀) (w₀ y₀ : C₀),
      IsFunField (AlgebraicClosure F) C₀ ∧ (∃ g : ℕ, IsGenus (AlgebraicClosure F) C₀ g) ∧
      y₀ ^ 2 + y₀ = (DicksonPolyRec (algebraMap (AlgebraicClosure F) C₀ a₀) 21).eval w₀ ∧
      ∀ b : C₀, b ∈ IntermediateField.adjoin (AlgebraicClosure F) ({w₀, y₀} : Set C₀) := by
  haveI : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  haveI : CharP (RatFunc (AlgebraicClosure F)) 2 :=
    charP_of_injective_algebraMap (algebraMap (AlgebraicClosure F) (RatFunc (AlgebraicClosure F))).injective 2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmd := dicksonPolyRec_monic_natDegree a₀ 21 (by norm_num)
  have hirr : Irreducible (artinSchreierRatFuncPoly (AlgebraicClosure F) 2 (DicksonPolyRec a₀ 21)) := by
    unfold artinSchreierRatFuncPoly
    exact irreducible_X_pow_char_sub_X_sub_C 2 _ (pow_sub_self_ne_polynomial_of_not_dvd 2 le_rfl _ (by rw [hmd.2]; norm_num)
      (by rw [hmd.2]; norm_num))
  haveI : Fact (Irreducible (artinSchreierRatFuncPoly (AlgebraicClosure F) 2 (DicksonPolyRec a₀ 21))) := ⟨hirr⟩
  haveI : CharP (AdjoinRoot (artinSchreierRatFuncPoly (AlgebraicClosure F) 2 (DicksonPolyRec a₀ 21))) 2 :=
    charP_of_injective_algebraMap (algebraMap (AlgebraicClosure F) _).injective 2
  refine ⟨AdjoinRoot (artinSchreierRatFuncPoly (AlgebraicClosure F) 2 (DicksonPolyRec a₀ 21)), inferInstance, inferInstance,
    artinSchreierZ _ 2 _, artinSchreierY _ 2 _, isFunField_artinSchreierAdjoinRoot le_rfl, exists_isGenus_artinSchreierAdjoinRoot le_rfl, ?_,
    fun b => by rw [adjoin_artinSchreier_coords_eq_top]; exact IntermediateField.mem_top⟩
  have h := artinSchreierY_pow_sub_self (K := AlgebraicClosure F) (p := 2) (f := DicksonPolyRec a₀ 21)
  rw [of_algebraMap_eq_aeval_artinSchreierZ] at h
  rw [← map_dicksonPolyRec, eval_map_algebraMap, ← h, CharTwo.sub_eq_add]

theorem dicksonFibreExists_holds : QuotientCurveFibres := by
  intro F _ _ _ _ a₀
  exact exists_dicksonCurve_fibre F a₀

end G
end PadicSections
