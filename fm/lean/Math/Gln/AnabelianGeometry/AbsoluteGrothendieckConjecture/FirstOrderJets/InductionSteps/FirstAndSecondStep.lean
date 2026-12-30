import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.ThirdStep
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.SenOperatorOnFunctions.Top

theorem st_p1 (hS : LevelGainExceedsBound p) : P1_Cut p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC T hTs hT hJ hO
  have low : ∀ j : ℕ, IsLowerSet (TotalAndWeightOneDegreeBelow j 1) := by
    rintro j ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq] at *
    omega
  have key : ∀ j : ℕ, FallingFactorialKillsBidegree p ρ T (TotalAndWeightOneDegreeBelow (j + 2) 1) 2 := by
    intro j
    induction j with
    | zero => exact hO
    | succ j ih =>
      refine hJ _ 0 ⟨by omega, low _, fun d hd => Nat.lt_succ_iff.1 hd.2, j + 1 + 2, by omega,
        fun d hd => hd.1, fun a ha => ⟨ha, one_pos⟩⟩ fun V hV hVo hN f hf hK => ?_
      refine hS H0 F ρ hC T hTs (TotalAndWeightOneDegreeBelow (j + 2) 1) (j + 2, 0) 2
        ((finite_totalDegreeBelow (j + 2)).subset fun d hd => hd.1) (low _) ?_ (by simp) ih ?_ V hV hVo hN f
        (U.polyDifference_subset_of_subset p ρ V ?_ hf) hK
      · rintro ⟨a, b⟩ h
        rw [Prod.lt_iff] at h
        simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq] at *
        omega
      · intro W hW1 hW2 hW3 q m hm
        refine fallingFactorial_eq_zero_of_le T (by norm_num : 1 ≤ 2) _ ?_
        rw [fallingFactorial_succ]
        simpa [PP] using (hT W hW1 hW2 hW3 q (j + 2)).1 m hm
      · rintro ⟨a, b⟩ ⟨h1, h2⟩
        simp only [TotalAndWeightOneDegreeBelow, Set.mem_insert_iff, Set.mem_ofPred_eq, Prod.mk.injEq] at *
        omega
  intro j V hV hVo hN f hf
  refine key j V hV hVo hN f (U.polyDifference_subset_of_subset p ρ V ?_ hf)
  intro d hd
  exact ⟨lt_of_lt_of_le hd.1 (by omega), hd.2⟩

theorem st_p2 (hS : LevelGainExceedsBound p) : P2_Cut p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC T hTs hT hJ hO j
  have low : ∀ i : ℕ, IsLowerSet (D2 j i) := by
    rintro i ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [D2, Set.mem_ofPred_eq] at *
    omega
  have key : ∀ i : ℕ, FallingFactorialKillsBidegree p ρ T (D2 j (i + 2)) 3 := by
    intro i
    induction i with
    | zero => exact hO j
    | succ i ih =>
      by_cases hij : i + 2 + 1 < j
      · refine hJ _ 1 ⟨le_rfl, low _, fun d hd => by rcases hd.2 with h | h <;> omega, j, by omega,
          fun d hd => hd.1, fun a ha => ⟨ha, Or.inl rfl⟩⟩ fun V hV hVo hN f hf hK => ?_
        refine hS H0 F ρ hC T hTs (D2 j (i + 2)) (i + 2, 1) 3
          ((finite_totalDegreeBelow j).subset fun d hd => hd.1) (low _) ?_ (by simp) ih ?_ V hV hVo hN f
          (U.polyDifference_subset_of_subset p ρ V ?_ hf) hK
        · rintro ⟨a, b⟩ h
          rw [Prod.lt_iff] at h
          simp only [D2, Set.mem_ofPred_eq] at *
          omega
        · intro W hW1 hW2 hW3 q m hm
          exact fallingFactorial_eq_zero_of_le T (by norm_num : 2 ≤ 3) _ ((hT W hW1 hW2 hW3 q (i + 2)).2 m hm)
        · rintro ⟨a, b⟩ ⟨h1, h2⟩
          simp only [D2, Set.mem_insert_iff, Set.mem_ofPred_eq, Prod.mk.injEq] at *
          omega
      · intro V hV hVo hN f hf
        refine ih V hV hVo hN f (U.polyDifference_subset_of_subset p ρ V ?_ hf)
        rintro ⟨a, b⟩ ⟨h1, h2⟩
        simp only [D2, Set.mem_ofPred_eq] at *
        omega
  intro V hV hVo hN f hf
  refine key j V hV hVo hN f (U.polyDifference_subset_of_subset p ρ V ?_ hf)
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  simp only [D2, Set.mem_ofPred_eq] at *
  omega

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps
