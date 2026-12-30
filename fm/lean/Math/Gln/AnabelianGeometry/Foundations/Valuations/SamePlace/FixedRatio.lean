import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace LevelZeroFixedRatio
open HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

theorem levelSubgroup_zero_eq_fixingSubgroup (m : ℕ) : GLa l D m 0 = (D.Km m).fixingSubgroup := by
  unfold GLa
  congr 1
  apply sup_eq_left.mpr
  unfold adjRoots
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  have : x = 1 := by simpa using hx
  rw [this]
  exact (D.Km m).one_mem

theorem isClosed_levelSubgroup_zero (hS : DensityEvaluationRootConditions p l D) (m : ℕ) : IsClosed (GLa l D m 0 : Set (GK K)) := by
  obtain ⟨-, hO, -⟩ := hS
  obtain ⟨-, -, -, -, -, -, -, hFD, -⟩ := hO
  have := (hFD m).1
  rw [levelSubgroup_zero_eq_fixingSubgroup]
  exact IntermediateField.fixingSubgroup_isClosed (D.Km m)

theorem fst_mem_of_mem_partnerPairLimitSet (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om)
    (hH : IsClosed (H : Set (GK K))) {g : GK K} {x : RatFuncZModGaloisGroup p} (h : (g, x) ∈ PartnerPairLimitSet p D e1 t H k0) :
    g ∈ H := by
  unfold PartnerPairLimitSet at h
  have h0 := Set.mem_iInter₂.mp h ∅ Set.finite_empty
  have hsub : {q : GK K × RatFuncZModGaloisGroup p | q.1 ∈ H ∧ q.2 ∈ ConstantsFixingSubgroup₂ p D e1 k0 ∧ ∃ u ∈ D.PL, below u ∉ (∅ : Set (ValuationSubring K)) ∧
      ∃ n, CPartner p D e1 t k0 q.1 u n q.2} ⊆ (H : Set (GK K)) ×ˢ Set.univ := by
    intro q hq
    exact ⟨hq.1, trivial⟩
  have hc : IsClosed ((H : Set (GK K)) ×ˢ (Set.univ : Set (RatFuncZModGaloisGroup p))) := hH.prod isClosed_univ
  exact (closure_minimal hsub hc h0).1

theorem fin_level (hS : DensityEvaluationRootConditions p l D) (s : Finset D.Om) : ∃ M, ∀ x ∈ s, x ∈ D.Omm M := by
  classical
  obtain ⟨-, hO, -⟩ := hS
  obtain ⟨-, hmono, hcov, -⟩ := hO
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨M', hM'⟩ := hcov a
    refine ⟨max M M', ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmono (le_max_right M M') hM'
    · exact hmono (le_max_left M M') (hM x hx)

end LevelZeroFixedRatio
end G
end PadicSections

namespace PadicSections
namespace G
namespace LevelZeroFixedRatio
open HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

theorem exists_level_coeff_mem_levelConstants (hS : DensityEvaluationRootConditions p l D) (P Q : Polynomial D.Om) (m : ℕ)
    (hPQ : ∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) :
    ∃ m', m ≤ m' ∧ ∀ n, P.coeff n ∈ LevelConstants p l D m' 0 ∧ Q.coeff n ∈ LevelConstants p l D m' 0 := by
  classical
  obtain ⟨M, hM⟩ := fin_level p l D hS (P.support.image P.coeff ∪ Q.support.image Q.coeff)
  have hmono : Monotone D.Omm := hS.2.1.2.1
  refine ⟨max m M, le_max_left m M, fun n => ?_⟩
  have hP : P.coeff n ∈ D.Omm (max m M) := by
    by_cases hn : n ∈ P.support
    · exact hmono (le_max_right m M) (hM _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)))
    · rw [Polynomial.notMem_support_iff.mp hn]; exact zero_mem _
  have hQ : Q.coeff n ∈ D.Omm (max m M) := by
    by_cases hn : n ∈ Q.support
    · exact hmono (le_max_right m M) (hM _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)))
    · rw [Polynomial.notMem_support_iff.mp hn]; exact zero_mem _
  exact ⟨⟨(le_sup_left : D.Omm (max m M) ≤ LevelCompositumField l D (max m M) 0) hP, (hPQ n).1⟩,
    ⟨(le_sup_left : D.Omm (max m M) ≤ LevelCompositumField l D (max m M) 0) hQ, (hPQ n).2⟩⟩

theorem eval_mem (e1 : D.Om → RatFuncZModClosure p) (k0 : Set D.Om) (R : Polynomial D.Om) (h : ∀ n, R.coeff n ∈ k0) :
    (cMapE1 p D e1 R).eval (cX p) ∈ IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' k0) := by
  unfold cMapE1
  rw [Polynomial.eval_finsetSum]
  refine IntermediateField.sum_mem _ (fun n _ => ?_)
  rw [Polynomial.eval_monomial]
  refine IntermediateField.mul_mem _ (IntermediateField.subset_adjoin _ _ ⟨_, h n, rfl⟩) ?_
  unfold cX
  exact pow_mem (IntermediateField.algebraMap_mem _ _) _

theorem fix_ratio (e1 : D.Om → RatFuncZModClosure p) (m' b : ℕ) (c : RatFuncZModGaloisGroup p) (hc : c ∈ LevelConstantsFixingSubgroup p l D e1 m' b)
    (P Q : Polynomial D.Om) (h : ∀ n, P.coeff n ∈ LevelConstants p l D m' b ∧ Q.coeff n ∈ LevelConstants p l D m' b) :
    c ((cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p)) =
      (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) := by
  have hm := IntermediateField.div_mem _ (eval_mem p D e1 _ P (fun n => (h n).1))
    (eval_mem p D e1 _ Q (fun n => (h n).2))
  exact (IntermediateField.mem_fixingSubgroup_iff _ c).mp hc _ hm

end LevelZeroFixedRatio
end G
end PadicSections
