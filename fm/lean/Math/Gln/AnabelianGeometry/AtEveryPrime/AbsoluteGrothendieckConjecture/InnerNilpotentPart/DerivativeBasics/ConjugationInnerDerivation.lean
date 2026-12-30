import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.ConjugationInnerDerivation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Conjugation

namespace AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conjugationShiftsByInnerDerivation_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : ConjugationShiftsByInnerDerivationAtEveryPrime p := by
  intro B c T hT V hO q
  have hC := DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have hB := basicProperties_derivative_of_prime_atEveryPrime p B c T hT V hO
  obtain ⟨hV, hVo, hN⟩ := hO
  refine ⟨fun k φ hφ => cj_mem_ew_atEveryPrime hC hT hV hVo q hφ, translateDerivativeAt T V q, fun n φ κ f hφ hκ h hk => ?_⟩
  have hP := comp_conj_mem_pol hV q h.1
  refine ⟨⟨hP, by simpa using h.2.1, fun u v => ?_⟩, fun y r hr => ?_, fun v => ?_⟩
  · have := h.2.2 ⟨q⁻¹ * u * q, by simpa using hV.conj_mem u u.2 q⁻¹⟩ ⟨q⁻¹ * v * q, by simpa using hV.conj_mem v v.2 q⁻¹⟩
    simp only [mul_assoc, mul_inv_cancel_left] at this
    simp only [cj, mul_assoc]
    exact this
  · have := hk (q⁻¹ * y * q) (q⁻¹ * r * q) (by simpa using ClosedNormalSubgroupData.nrm.conj_mem r hr q⁻¹)
    simpa only [mul_assoc, mul_inv_cancel_left] using this
  · obtain ⟨s1, s2, s3⟩ := hB.st 3 f h.1
    have hg : (fun v : V => T f v - ((0 : ℤ) + (1 : ℤ) : ℂ_[p]) * f v) ∈ HomsKillingCusps p V :=
      ⟨hB.hom 0 1 n φ κ f hφ hκ h, fun r hr => by
        have a := hk 1 r hr
        have b := s3 hk 1 r hr
        rw [one_mul] at a b
        simp only [a, b, h.2.1, s2 h.2.1, mul_zero, sub_zero]⟩
    obtain ⟨n0, h0, n1, h1, e⟩ := hB.dec _ hg
    have e' : ∀ v : V, (T f - f) v = n0 v + n1 v := fun v => by simpa using congrFun e v
    have hgP : T f - f ∈ Pol p V 3 := (polynomialFunctionSubmodule p V 3).sub_mem s1 h.1
    have hgq : T (fun y => f (q⁻¹ * y * q)) - (fun y => f (q⁻¹ * y * q)) ∈ Pol p V 3 :=
      (polynomialFunctionSubmodule p V 3).sub_mem (hB.st 3 _ hP).1 hP
    have a := derivative_eq_weightOne_part_atEveryPrime hC hT hV hVo h0 h1 (finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo hgP) e'
      ⟨q⁻¹ * v * q, by simpa using hV.conj_mem v v.2 q⁻¹⟩
    have b := derivative_eq_weightOne_part_atEveryPrime hC hT hV hVo
      (φ0 := cj p hV q n0 - ∑ i, translateDerivativeAt T V q (κ i) • cj p hV q (φ i))
      (φ1 := cj p hV q n1 + ∑ i, translateDerivativeAt T V q (φ i) • cj p hV q (κ i))
      (Submodule.sub_mem _ (cj_mem_ew_atEveryPrime hC hT hV hVo q h0)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (cj_mem_ew_atEveryPrime hC hT hV hVo q (hφ i))))
      (Submodule.add_mem _ (cj_mem_ew_atEveryPrime hC hT hV hVo q h1)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (cj_mem_ew_atEveryPrime hC hT hV hVo q (hκ i))))
      (finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo hgq) (fun w => by
        have d := e' ⟨q⁻¹ * w * q, by simpa using hV.conj_mem w w.2 q⁻¹⟩
        rw [Pi.sub_apply, senOperator_comp_conj_eq_add_sum_atEveryPrime hC hT hV hVo q (fun i => ew_le_homSubmodule 0 (hφ i)) (fun i => ew_le_homSubmodule 1 (hκ i)) h w]
        simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib] at d ⊢
        show _ = n0 _ - _ + (n1 _ + _)
        linear_combination d) v
    simp only [NN]
    rw [b, a]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl

end

end AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
