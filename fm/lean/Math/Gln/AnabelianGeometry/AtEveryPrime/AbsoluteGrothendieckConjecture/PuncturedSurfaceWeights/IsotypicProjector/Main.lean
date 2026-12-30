import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IsotypicProjector.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements


namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CharacterAverageTrace
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem momentEqIndexMulDistribution_holds_atEveryPrime : MomentEqIndexMulDistributionAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp j Q hQ V M hVo hMo hMn hMV ψ hψ Th hTh f hf
  obtain ⟨hfdM, hex, huniq, ⟨S, hS⟩, hC⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main_atEveryPrime p H0 F ρ hyp M hMn hMo
  choose c' hc' using fun x => (hC x).1
  have hcom : ∀ x, Commute Th (c' x) := fun x => (hC x).2.2 Th (c' x) hTh (hc' x)
  have : Finite (V ⧸ M.subgroupOf V) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ V M hVo hMo
  let _ : Fintype (V ⧸ M.subgroupOf V) := Fintype.ofFinite _
  have hP := isotypicAverage_proj p M V hMn ψ hψ c' hc'
  have hcP : Commute Th (isotypicAverage p M V ψ c') := by
    unfold isotypicAverage
    exact (Commute.sum_right _ _ _ fun x _ => (hcom _).smul_right _).smul_right _
  have e1 := trace_pow_mul_proj_eq_sum_finrank_eigenspace p Th _ _ S (hS Th hTh) hP hcP j
  have hSen : SenOp p ρ M = Th := by
    unfold SenOp
    rw [dif_pos hex]
    exact huniq _ _ hex.choose_spec hTh
  have hConj : ∀ d, ConjOp p M d = c' d := by
    intro d
    unfold ConjOp
    rw [dif_pos (hC d).1]
    exact (hC d).2.1 _ _ (hC d).1.choose_spec (hc' d)
  have e2 := isotypic_projector_eq_sum_cosets p ρ j Q hQ V M hMo hMn hMV ψ hψ f
    (fun z hz => by rw [hf z, dif_pos hz]) (fun z hz => by rw [hf z, dif_neg hz])
  simp only [cosetMoment, hSen, hConj] at e2
  rw [e2, pj, ← e1, trace_avg, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm, index_mul_inv_index_mul_eq_inv_card_quotient p V M hVo hMV]
  ring

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CharacterAverageTrace
