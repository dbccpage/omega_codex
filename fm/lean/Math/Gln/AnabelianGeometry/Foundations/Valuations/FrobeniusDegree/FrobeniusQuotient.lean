import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeFamily
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Constants

noncomputable section

namespace PadicSections
namespace G
namespace LevelConstantsFixedEval

open HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

theorem mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (m b : ℕ) (g : GK K) (x : RatFuncZModGaloisGroup p)
    (h : (g, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b) : g ∈ GLa l D m b ∧ x ∈ LevelConstantsFixingSubgroup p l D e1 m b := by
  have h0 := Set.mem_iInter₂.1 h (∅ : Set (ValuationSubring K)) Set.finite_empty
  have hcl : IsClosed ((GLa l D m b : Set (GK K)) ×ˢ (LevelConstantsFixingSubgroup p l D e1 m b : Set (RatFuncZModGaloisGroup p))) :=
    (isClosed_fixingSubgroup_of_isAlgebraic _).prod (isClosed_fixingSubgroup_of_isAlgebraic _)
  have hsub := closure_minimal (s := {q : GK K × RatFuncZModGaloisGroup p | q.1 ∈ GLa l D m b ∧
      q.2 ∈ ConstantsFixingSubgroup₂ p D e1 (LevelConstants p l D m b) ∧ ∃ u ∈ D.PL, below u ∉ (∅ : Set (ValuationSubring K)) ∧
      ∃ n, CPartner p D e1 t (LevelConstants p l D m b) q.1 u n q.2})
    (fun q hq => show q.1 ∈ (GLa l D m b : Set (GK K)) ∧ q.2 ∈ (LevelConstantsFixingSubgroup p l D e1 m b : Set (RatFuncZModGaloisGroup p)) from ⟨hq.1, hq.2.1⟩) hcl
  exact hsub h0

theorem fix_eval (e1 : D.Om → RatFuncZModClosure p) (m b : ℕ) (x : RatFuncZModGaloisGroup p) (hx : x ∈ LevelConstantsFixingSubgroup p l D e1 m b)
    (P : Polynomial D.Om) (hP : ∀ n, P.coeff n ∈ LevelConstants p l D m b) :
    x ((cMapE1 p D e1 P).eval (cX p)) = (cMapE1 p D e1 P).eval (cX p) := by
  unfold cMapE1
  rw [Polynomial.eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.eval_monomial, map_mul, map_pow]
  have hX : x (cX p) = cX p := x.commutes _
  have hc : x (e1 (P.coeff n)) = e1 (P.coeff n) := by
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx (e1 (P.coeff n))
      (IntermediateField.subset_adjoin _ _ ⟨P.coeff n, hP n, rfl⟩)
    exact this
  rw [hX, hc]

theorem fr_bar [CharP (Cl K) p] (m' : ℕ) (ph ph' : GK K) (hph : ph ∈ (D.Km m').fixingSubgroup)
    (hph' : ph' ∈ (D.Km m').fixingSubgroup) (s s' : ValuationSubring (Cl K)) (N : ℕ)
    (hF : Fr p ph s N) (hF' : Fr p ph' s' N) :
    ph * ph'⁻¹ ∈ barPart (K := K) p (D.Km m').fixingSubgroup := by
  refine ⟨Subgroup.mul_mem _ hph (Subgroup.inv_mem _ hph'), ?_⟩
  intro c hc
  have hd : ph'⁻¹ c ∈ kSet (K := K) p := by
    obtain ⟨k, hk, hck⟩ := hc
    exact ⟨k, hk, by rw [← map_pow, hck]⟩
  have h1 : ph' (ph'⁻¹ c) = (ph'⁻¹ c) ^ (p ^ N) := ConstantsValuationRigidity.fr_const hF' hd
  have h2 : ph (ph'⁻¹ c) = (ph'⁻¹ c) ^ (p ^ N) := ConstantsValuationRigidity.fr_const hF hd
  have h3 : ph' (ph'⁻¹ c) = c := by
    show (ph' * ph'⁻¹) c = c
    rw [mul_inv_cancel]; rfl
  show ph (ph'⁻¹ c) = c
  rw [h2, ← h1, h3]

end LevelConstantsFixedEval
end G
end PadicSections

end
