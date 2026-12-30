import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.DerivativeFromBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.PadicComplex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.TateSenDescent.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.PowerNorm

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂
  AbsoluteGrothendieck.SenDataFromTilt.WeakDecompletion Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_cyclotomicCharValue_pow_prime_pow_sub_one (hp3 : 3 ≤ p) (γ : baseGaloisGroup p) (m v : ℕ) (hm : 1 ≤ m)
    (hγ : ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(m : ℤ))) :
    ‖cyclotomicCharValue p (γ ^ (p ^ v)) - 1‖ = (p : ℝ) ^ (-((m + v : ℕ) : ℤ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hle : ‖cyclotomicCharValue p γ - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [hγ]
    calc (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-(1 : ℤ)) :=
          zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)
      _ = (p : ℝ)⁻¹ := zpow_neg_one _
  have e : cyclotomicCharValue p (γ ^ (p ^ v)) = (cyclotomicCharValue p γ) ^ (p ^ v) := by
    simp [cyclotomicCharValue, map_pow, Units.val_pow_eq_pow_val]
  rw [e, AbsoluteGrothendieck.SenOperatorRankOne.A.norm_pow_prime_pow_sub_one hp3 _ hle v, PadicInt.norm_p_pow, hγ, ← zpow_add₀ hp0.ne']
  congr 1
  push_cast; ring

theorem Claim_of_parts (hp3 : 3 ≤ p) {Cb : Type} [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) (hCP : CharPNormalCosetFamily)
    (hT23 : cyclotomicTateSenProjection p) (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) (hDB : existsDifferentiableBasis p) :
    TiltCongruentCocyclesDerivatives p TD := by
  intro I _ H Ub Un hH hUb hUn hcong
  obtain ⟨H', γ, m, c', B, B', hH'o, hH'H, hγ, hm, hγm, hH'm, hBM, hB'M, hBB', hB'B, hB1, hB'1,
    hfix, hpow, hnorm, d, Q, e', ep, hQ1, hQ2, hcard, he, hep0, hep1, hdet, hpowe⟩ :=
    hCP p hp3 Cb TD I H Ub hH hUb
  refine ⟨((m + c' + 5 : ℕ) : ℝ), fun n => ?_⟩
  obtain ⟨Bt'', hTr⟩ := untiltTransfer_of_three_le hp3 TD I H Ub Un hH hUb hUn hcong H' γ m c' B B' d Q e' ep
    hH'o hH'H hγ hm hγm hH'm hBM hB'M hBB' hB'B hB1 hB'1 hfix hpow hnorm ⟨hQ1, hQ2⟩ hcard he hep0
    hep1 hdet hpowe n
  have hlev := norm_cyclotomicCharValue_pow_prime_pow_sub_one hp3 γ m (n + 2 + c') hm hγm
  have hl : 3 ≤ m + (n + 2 + c') := by omega
  obtain ⟨H'', F, F', G, hH''H', hDBF, hGn, hF'n⟩ := hDB (tateSenTraceCp_of_tiltData p hp3 TD) weak_decompletion hT23 I H H'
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
  calc matrixSupNorm G * matrixSupNorm F' ≤ (p : ℝ) ^ (((m + (n + 2 + c') : ℕ) : ℝ) + 2) * p :=
        mul_le_mul hGn hF'n (matrixSupNorm_nonneg _) (by positivity)
    _ = (p : ℝ) ^ ((n : ℝ) + ((m + c' + 5 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add_one hp0.ne']
        congr 1
        push_cast; ring

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
