import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.InductionStep

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

theorem tiltModulesFree_holds (p : ℕ) [Fact p.Prime] : TiltModulesFree p := by
  intro K _ _ _ _ _ E _ _ _ _ _ T h LL
  have hS : ∀ j : ℕ, isGeneratedByWittMatrix T LL j := by
    intro j
    induction j with
    | zero => exact isGeneratedByWittMatrix_zero T LL
    | succ j ih => exact isGeneratedByWittMatrix_succ T LL j ih
  choose g gi hg hN using hS
  classical
  refine ⟨fun j => if j = 0 then 1 else (g j).map (inc p E),
    fun j => if j = 0 then 1 else gi j, by simp, fun j => ?_, fun j x => ?_⟩
  · by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, if_false]
      exact hg j
  · by_cases hj : j = 0
    · subst hj
      simp only [if_true]
      exact norm_coeff_mulVec_le_one_iff_mem_module T LL 0 1 1 S0_mul (S0_N T LL) x
    · simp only [hj, if_false]
      exact norm_coeff_mulVec_le_one_iff_mem_module T LL j (g j) (gi j) (hg j) (hN j) x

end AbsoluteGrothendieck.TiltCurvesLeaf
