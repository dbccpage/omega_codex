import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.Statement

noncomputable section

namespace PadicSections
namespace G

theorem fixes_eval_transport_polynomial {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : HE.Datum K)
    (e1 : D.Om → HE.RatFuncZModClosure p) (m b : ℕ) (x : HE.RatFuncZModGaloisGroup p) (hx : x ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b)
    (P : Polynomial D.Om) (hP : ∀ n, P.coeff n ∈ HE.LevelConstants p l D m b) :
    x ((HE.cMapE1 p D e1 P).eval (HE.cX p)) = (HE.cMapE1 p D e1 P).eval (HE.cX p) := by
  have hfix : ∀ a ∈ IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' HE.LevelConstants p l D m b), x a = a :=
    fun a ha => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx a ha
  apply hfix
  unfold HE.cMapE1
  rw [Polynomial.eval_finsetSum]
  refine IntermediateField.sum_mem _ fun n _ => ?_
  rw [Polynomial.eval_monomial]
  refine IntermediateField.mul_mem _ (IntermediateField.subset_adjoin (RatFunc (ZMod p)) (e1 '' HE.LevelConstants p l D m b) ⟨_, hP n, rfl⟩) ?_
  refine pow_mem ?_ n
  unfold HE.cX
  exact IntermediateField.algebraMap_mem _ (RatFunc.X : RatFunc (ZMod p))

theorem cLStarA2_holds : KummerQuotientIsRootOfUnity := by
  intro p l _ K _ D e1 m b x hx P Q hPQ w hw hwe
  have hP := fixes_eval_transport_polynomial p l D e1 m b x hx P fun n => (hPQ n).1
  have hQ := fixes_eval_transport_polynomial p l D e1 m b x hx Q fun n => (hPQ n).2
  have hxw : (x w) ^ (HE.Qb l D b - 1) = w ^ (HE.Qb l D b - 1) := by
    rw [← map_pow, hwe, map_div₀, hP, hQ]
  have hw0 : w ^ (HE.Qb l D b - 1) ≠ 0 := pow_ne_zero _ hw
  rw [div_pow, hxw, div_self hw0]

end G
end PadicSections

end
