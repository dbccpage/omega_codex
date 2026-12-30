import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.BasisStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.PadicComplex

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂
  AbsoluteGrothendieck.SenDataFromTilt.WeakDecompletion Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tiltCongruentCocyclesDerivatives_of_differentiableBasis_atEveryPrime (hp3 : 2 ≤ p) {Cb : Type} [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) (hCP : CharPNormalCosetFamilyAtEveryPrime)
    (hT23 : cyclotomicTateSenProjectionAtEveryPrime p) (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) (hDB : existsDifferentiableBasisAtEveryPrime p) :
    TiltCongruentCocyclesDerivatives p TD := by
  intro I _ H Ub Un hH hUb hUn hcong
  obtain ⟨H', γ, m, c', B, B', hH'o, hH'H, hγ, hm, hγm, hH'm, hBM, hB'M, hBB', hB'B, hB1, hB'1,
    hfix, hpow, hnorm, d, Q, e', ep, hQ1, hQ2, hcard, he, hep0, hep1, hdet, hpowe⟩ :=
    hCP p hp3 Cb TD I H Ub hH hUb
  refine ⟨((m + c' + 7 : ℕ) : ℝ), fun n => ?_⟩
  obtain ⟨Bt'', hTr⟩ := untiltTransfer_of_two_le_atEveryPrime hp3 TD I H Ub Un hH hUb hUn hcong H' γ m c' B B' d Q e' ep
    hH'o hH'H hγ (by omega) hγm hH'm hBM hB'M hBB' hB'B hB1 hB'1 hfix hpow hnorm ⟨hQ1, hQ2⟩ hcard he hep0
    hep1 hdet hpowe n
  have hlev := AbsoluteGrothendieck.Q2.norm_cyclotomicCharValue_pow_prime_pow_sub_one₂ γ m (n + 2 + c') (by omega) hγm
  have hl : 5 ≤ m + (n + 2 + c') := by omega
  obtain ⟨H'', F, F', G, hH''H', hDBF, hGn, hF'n⟩ := hDB (tateSenTraceCp_of_tiltData_atEveryPrime p hp3 TD) weak_decompletion hT23 I H H'
    (Un n) (γ ^ (p ^ (n + 2 + c'))) (m + (n + 2 + c')) _ Bt'' d Q _ ep hH (hUn n) hH'o hH'H hnorm
    (pow_mem hγ _) hl hlev hTr
  obtain ⟨hTh, hIsD⟩ := derivativeFromDiffBasis_holds hD0 I H H'' (Un n) F F' G hH (hUn n) (hH''H'.trans hH'H) hDBF
  refine ⟨tsumMatrixMul G F', hTh, ?_, hIsD⟩
  obtain ⟨-, -, hF'm, hGm, -⟩ := hDBF
  have hmul : matrixSupNorm (tsumMatrixMul G F') ≤ matrixSupNorm G * matrixSupNorm F' := by
    let mG : nullColMatrix ℂ_[p] I := ⟨G, hGm⟩
    let mF' : nullColMatrix ℂ_[p] I := ⟨F', hF'm⟩
    have := norm_mul_le mG mF'
    exact this
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine hmul.trans ?_
  calc matrixSupNorm G * matrixSupNorm F' ≤ (p : ℝ) ^ (((m + (n + 2 + c') : ℕ) : ℝ) + 4) * p :=
        mul_le_mul hGn hF'n (matrixSupNorm_nonneg _) (by positivity)
    _ = (p : ℝ) ^ ((n : ℝ) + ((m + c' + 7 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add_one hp0.ne']
        congr 1
        push_cast; ring

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
