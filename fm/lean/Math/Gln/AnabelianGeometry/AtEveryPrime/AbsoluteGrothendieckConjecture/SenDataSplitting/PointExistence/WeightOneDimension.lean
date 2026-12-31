import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightOneDimension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightOneSpan

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weight_one_dimension_holds_atEveryPrime : Dim_Cut_atEveryPrime p := by
  intro X M
  obtain ⟨-, -, act, c, up, U, hP, -, hB⟩ := M.ex
  have hHT := hB.1
  refine ⟨functionalCoords c, fun j => form_functionalCoords_mem_weight_one₃_atEveryPrime hP hHT j, ?_, fun c' hc' => mem_span_functionalCoords_of_weight_one₂_atEveryPrime X.hyp.1.1 hP hHT c' hc', ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hz : ∀ a, ∑ j, g j * c j a + ∑ l, (0 : Fin M.e → ℂ_[p]) l * up l a = 0 := by
      intro a
      have h1 := congrArg (fun w => ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * w i) hg
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum] at h1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      calc ∑ j, g j * c j a
          = ∑ j, ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * (g j * functionalCoords c j i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c j) (hHT.2.2.1 j) a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [functionalCoords]
            ring
        _ = 0 := by rw [Finset.sum_comm]; exact h1
    have h := (hHT.2.2.2.2.2.2.2 g 0 hz).1
    exact fun j => congrFun h j
  · intro a ha
    have h0 := hHT.2.2.2.2.1 (toV p a) fun j => by
      rw [apply_toV_eq_form (c j) (hHT.2.2.1 j)]
      exact ha j
    funext i
    have h1 := congrFun h0 i
    simp only [toV, Pi.zero_apply] at h1
    rw [Pi.zero_apply]
    exact PadicInt.coe_eq_zero.mp h1

end

end AbsoluteGrothendieck.W71.Ex
