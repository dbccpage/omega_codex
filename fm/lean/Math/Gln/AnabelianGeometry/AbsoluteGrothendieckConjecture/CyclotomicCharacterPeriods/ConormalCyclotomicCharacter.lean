import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.PeriodNonvanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.CofactorNonvanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FontaineTheta.GaloisAction

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂ WittVector
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem thetaConormalCyclotomicCharacter_of_kernelPrincipal (hB : cyclotomicWittMapValues p k) (hK : thetaKernelPrincipal p k) : thetaConormalCyclotomicCharacter p k := by
  intro η hη α hα
  have hα0 := ne_zero_of_untilt_pow_eq_primitiveRoot_sub_one hB η hη α hα
  obtain ⟨r, hr⟩ := hK.ker η hη α hα (cyclotomicWittOf p k (thetaKernelGenerator p)) (by
    rw [hB.th_of]; exact congrArg Subtype.val (theta_xi (p := p)))
  refine ⟨cyclotomicWittTheta k η hη r * thetaTiltLogEpsilon p, mul_ne_zero (cyclotomicWittTheta_cofactor_ne_zero hB hK η hη α hα r hr) thetaTiltLogEpsilon_ne_zero, ?_⟩
  intro σ v hσ hv
  set ε := rootOfUnityTiltPow (1 : ℤ_[p])
  set κ := rootOfUnityTiltPow (inertiaCyclotomicCharVal p σ)
  have hWe : WittVector.map (galoisHomTiltIntegers p σ) (teichmuller p ε - 1) = thetaKernelGenerator p * teichmullerSubOneQuotient κ := by
    have e : galoisHomTiltIntegers p σ ε = κ := smul_rootOfUnityTiltPow_one σ
    rw [map_sub, map_teichmuller, map_one, e, teichmullerSubOneQuotient_spec (rootOfUnityTiltPow_untilt _)]
  have hAε : cyclotomicWittOf p k (teichmuller p ε - 1) = cyclotomicWittXi k α * r * cyclotomicWittOf p k (teichmullerSubOneQuotient ε) := by
    rw [teichmullerSubOneQuotient_spec (rootOfUnityTiltPow_untilt 1), map_mul, hr]
  have h1 := congrArg (cyclotomicWittAction p k σ) hAε
  rw [hB.act_of, hWe, map_mul, hr, map_mul, map_mul, hv, hB.act_of] at h1
  have hc := sub_eq_zero.1 (hK.nzd α (v * cyclotomicWittAction p k σ r *
      cyclotomicWittOf p k (WittVector.map (galoisHomTiltIntegers p σ) (teichmullerSubOneQuotient ε)) - r * cyclotomicWittOf p k (teichmullerSubOneQuotient κ)) hα0
    (by linear_combination -h1))
  have hθ := congrArg (cyclotomicWittTheta k η hη) hc
  rw [map_mul, map_mul, map_mul, hB.th_of, hB.th_of, hB.th_act η hη σ r hσ] at hθ
  have hn : fontaineThetaComplexPadic p (WittVector.map (galoisHomTiltIntegers p σ) (teichmullerSubOneQuotient ε)) = σ • thetaTiltLogEpsilon p :=
    thetaGaloisEquivariant_holds σ _
  have hl : fontaineThetaComplexPadic p (teichmullerSubOneQuotient κ) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * thetaTiltLogEpsilon p := thetaTiltLogOfTiltPow_holds _
  rw [hn, hl] at hθ
  have hsm : σ • (cyclotomicWittTheta k η hη r * thetaTiltLogEpsilon p) = σ • cyclotomicWittTheta k η hη r * σ • thetaTiltLogEpsilon p :=
    padicInertiaSubgroup_smul_mul σ _ _
  rw [hsm]
  show _ = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * _
  linear_combination hθ

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
