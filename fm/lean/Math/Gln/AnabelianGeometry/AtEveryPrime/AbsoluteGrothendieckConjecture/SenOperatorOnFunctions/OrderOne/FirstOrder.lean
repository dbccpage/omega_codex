import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.FirstOrder
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.BidegreeZeroStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Setting


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis AbsoluteGrothendieck.SenOperatorOnFunctions.Top Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem orderTwoFirstStep_of_frameExists_atEveryPrime (thetaBaseExists₂ : BaseStep₂AtEveryPrime p) (hLEI : DirectionalLeibnizRuleAtEveryPrime p) (hQF : BidegreeSpaceBasicPropertiesAtEveryPrime p) (hpolyDiffFiniteDim : PolyDifferenceFiniteDimAtEveryPrime p)
    (hframeExists : FrameExistsAtEveryPrime p) (hALG : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p) (hWT : WeightVectorIsEigenvectorAtEveryPrime p) (hINV : InvarianceStepAtEveryPrime p) : OrderTwoFirstStepAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc T hT V hN hV f hf
  have hC := senOnFunctions_setting_holds_atEveryPrime p H0 F ρ g n α β x hM hW c hc
  have hB : ∀ f ∈ Pol p V 3, f ∈ IntegerEigenvectorSpan T Set.univ := thetaBaseExists₂ H0 F ρ g n α β x hM hW c hc T hT V hN hV
  have hb := tgt_b_atEveryPrime p hpolyDiffFiniteDim hALG hWT hINV hframeExists hQF hLEI ρ hC T hT V hN hV hB
  have hSS0 : ∀ e ∈ BidegreeFunctionals p ρ V ∅, e = 0 := by
    intro e he
    funext y
    have h := he.2.2 y
    have hE : {h : V → ℂ_[p] | ∃ d ∈ (∅ : Set (ℕ × ℕ)), h ∈ Mon p ρ V d} = ∅ := by ext; simp
    rw [BidegreeProductSpan, hE, Submodule.span_empty] at h
    have h0 := congrFun ((Submodule.mem_bot ℂ_[p]).mp h) 1
    simp only [dy, OneMemClass.coe_one, one_mul, he.2.1, sub_zero, Pi.zero_apply] at h0
    simpa using h0
  obtain ⟨R, w, L, hw1, hLT, hLc, hLcrit⟩ := hLEI H0 F ρ hC T hT V hN hV 2
  have hQ := hQF H0 F ρ hC V hN hV
  obtain ⟨S, hS⟩ := hQ.2.2.2.2.2.2.2.2.2 (TotalDegreeBelow 2)
  have hDGsubDJ : TotalAndWeightOneDegreeBelow 2 1 ⊆ TotalDegreeBelow 2 := by intro d hd; exact hd.1
  have hfJ : f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow 2) := SS_mono₂ p ρ V hDGsubDJ hf
  have hT2 : ∀ g ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow 2), T g ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow 2) := fun g hg => (hLT (TotalDegreeBelow 2) subset_rfl g hg).1
  have hTf := hT2 f hfJ
  have hhJ : PP T 2 f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow 2) := by
    have hmem : f ∈ S := by rw [← SetLike.mem_coe, hS]; exact hfJ
    have h4 := fallingFactorial_mem T S (fun g hg => by
      rw [← SetLike.mem_coe, hS] at hg ⊢; exact hT2 g hg) 2 f hmem
    rw [← SetLike.mem_coe, hS] at h4; exact h4
  have hs0 : auxiliaryTransform 0 (TotalAndWeightOneDegreeBelow 2 1) ⊆ TotalAndWeightOneDegreeBelow 1 1 := by
    intro d hd
    simp only [auxiliaryTransform] at hd
    have h1 : d.1 + 1 + d.2 < 2 := hd.1
    show d.1 + d.2 < 1 ∧ d.2 < 1
    omega
  have hs1 : auxiliaryTransform 1 (TotalAndWeightOneDegreeBelow 2 1) ⊆ ∅ := by
    intro d hd
    simp only [auxiliaryTransform, one_ne_zero, if_false] at hd
    have h1 : d.2 + 1 < 1 := hd.2
    omega
  have hLi : ∀ i, L i (PP T 2 f) = 0 := by
    intro i
    rw [fallingFactorial_two, map_sub]
    have e1 := hLc f hfJ i
    have e2 := hLc (T f) hTf i
    have hLf := (hLT (TotalAndWeightOneDegreeBelow 2 1) hDGsubDJ f hf).2 i
    rcases (show w i = 0 ∨ w i = 1 by have := hw1 i; omega) with h | h
    · rw [h] at e1 e2 hLf
      simp only [Nat.cast_zero, zero_smul, add_zero] at e1 e2
      rw [e2, e1]
      have h5 := hb _ (SS_mono₂ p ρ V hs0 hLf)
      rw [fallingFactorial_two] at h5
      exact h5
    · rw [h] at hLf
      have h0 : L i f = 0 := hSS0 _ (SS_mono₂ p ρ V hs1 hLf)
      rw [e2, e1, h0]
      simp
  have hh11 : PP T 2 f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1) := by
    refine hLcrit Set.univ (TotalAndWeightOneDegreeBelow 1 1) _ hhJ (fun i _ => ?_) (fun d _ h0 h1 => ?_)
    · rw [hLi i]; exact zero_mem_SS p ρ V _
    · have a0 := h0 (Set.mem_univ _)
      have a1 := h1 (Set.mem_univ _)
      show d.1 + d.2 < 1 ∧ d.2 < 1
      omega
  exact fallingFactorial_eq_zero_of_sq_eq_zero T 2 f (hB f (hQ.2.2.2.2.2.2.2.2.1 2 hfJ)) (hb _ hh11)

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
