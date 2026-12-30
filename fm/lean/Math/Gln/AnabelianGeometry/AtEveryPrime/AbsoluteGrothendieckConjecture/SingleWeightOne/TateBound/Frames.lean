import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.Frames
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Theorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.PadicComplex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.FrameExtension

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Claim Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def hasFrameAtLevelAtEveryPrime {I : Type} [Nonempty I] (H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (L : ℕ) : Prop :=
  ∃ (d : ℕ) (g : Fin (d + 1) × I → I → ℂ_[p]) (Y1 Λ : nullColMatrix ℂ_[p] (Fin (d + 1) × I))
    (lam : ℂ_[p]) (lg : ℤ_[p] → ℤ_[p]) (i0 : Fin (d + 1)) (F' : I → I → ℂ_[p]),
    (∀ j i, ‖g j i‖ ≤ 1) ∧ (∀ j, Tendsto (g j) cofinite (𝓝 0)) ∧
    lam ≠ 0 ∧ ‖Y1 - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ ∧
    (∀ σ : baseGaloisGroup p, inertiaCyclotomicChar p σ = 1 → lg (cyclotomicCharValue p σ) = 0) ∧
    (∀ σ ∈ levelSubgroupOf H' L, ∀ j i, semilinearMatrixAction p V σ (g j) i =
      ∑' j', (matrixPadicPow p Y1 (lg (cyclotomicCharValue p σ))).1 j' j * g j' i) ∧
    Tendsto (fun a : ℤ_[p] => ‖nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ *
      (matrixPadicPow p Y1 a - 1) - Λ‖) (𝓝[≠] 0) (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ σ in 𝓝[{σ | σ ∈ levelSubgroupOf H' L ∧ inertiaCyclotomicChar p σ ≠ 1}] 1, ∀ j i,
      ‖(cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ (g j) i - g j i) -
        ∑' j', (nullColScalarMatrix lam⁻¹ * Λ).1 j' j * g j' i‖ ≤ ε) ∧
    isNullColMatrix (fun i k => g (i0, k) i) ∧ isNullColMatrix F' ∧
    tsumMatrixMul (fun i k => g (i0, k) i) F' = infiniteIdentityMatrix ∧
    tsumMatrixMul F' (fun i k => g (i0, k) i) = infiniteIdentityMatrix ∧ matrixSupNorm F' ≤ p

theorem exists_isOpen_subgroup_hasFrameAtLevel_atEveryPrime (hp3 : 2 ≤ p) {Cb : Type} [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) (I : Type) [Nonempty I]
    (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb)
    (Un : ℕ → baseGaloisGroup p → I → I → ℂ_[p]) (hH : IsOpen (H : Set (baseGaloisGroup p)))
    (hUb : isIntegralContinuousCocycle p H Ub) (hUn : ∀ n, isIntegralContinuousCocycle p H (Un n))
    (hcong : ∀ n, ∀ σ ∈ H, ∀ i j, ‖Un n σ i j -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (Ub σ i j))‖ ≤ (p : ℝ)⁻¹) :
    ∃ (H' : Subgroup (baseGaloisGroup p)) (c : ℕ), IsOpen (H' : Set (baseGaloisGroup p)) ∧ H' ≤ H ∧
      ∀ n : ℕ, hasFrameAtLevelAtEveryPrime H' (Un n) (n + c) := by
  obtain ⟨H', γ, m, c', B, B', hH'o, hH'H, hγ, hm, hγm, hH'm, hBM, hB'M, hBB', hB'B, hB1, hB'1,
    hfix, hpow, hnorm, d, Q, e', ep, hQ1, hQ2, hcard, he, hep0, hep1, hdet, hpowe⟩ :=
    AbsoluteGrothendieck.SenDataFromTilt.CharP.charP_tilt_descent_basis_atEveryPrime p hp3 Cb TD I H Ub hH hUb
  refine ⟨H', m + c' + 5, hH'o, hH'H, fun n => ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hT1C := AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData_atEveryPrime p hp3 TD
  obtain ⟨Bt'', hTr0⟩ := untiltTransfer_of_two_le_atEveryPrime hp3 TD I H Ub Un hH hUb hUn hcong H' γ m c' B B' d Q e'
    ep hH'o hH'H hγ (by omega) hγm hH'm hBM hB'M hBB' hB'B hB1 hB'1 hfix hpow hnorm ⟨hQ1, hQ2⟩ hcard he
    hep0 hep1 hdet hpowe n
  obtain ⟨Bt, b, hTr⟩ : ∃ (Bt : I → I → ℂ_[p]) (b : Fin d → ℂ_[p]),
      untiltBasisConclusion p H' (Un n) (γ ^ (p ^ (n + 2 + c'))) Bt Bt'' Q b ep := ⟨_, _, hTr0⟩
  have hlev := AbsoluteGrothendieck.Q2.norm_cyclotomicCharValue_pow_prime_pow_sub_one₂ γ m (n + 2 + c') (by omega) hγm
  have hl : 5 ≤ m + (n + 2 + c') := by omega
  have hg0 : γ ^ (p ^ (n + 2 + c')) ∈ H' := pow_mem hγ _
  obtain ⟨F0, F0', hF0m, hF0'm, h1, h2, hF0b, hF0'b, hfixF, hD⟩ :=
    exists_integral_fixed_basis hT1C I H H' (Un n) _ Bt Bt'' d Q b ep hH (hUn n) hH'o hH'H hg0 hTr
  obtain ⟨-, -, -, -, -, -, -, -, hReps, hcard', hb, hep0', hep1', hdet'⟩ := hTr
  set ep2 := max ep (1 / 16 : ℝ) with hep2
  have hep20 : 0 ≤ ep2 := le_max_of_le_left hep0'
  have hep21 : ep2 < 1 / 8 := max_lt hep1' (by norm_num)
  have hdet2 : (p : ℝ) ^ (-ep2) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)).det‖ :=
    (Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg (le_max_left _ _))).trans hdet'
  have hD2 : matrixSupNorm (tsumMatrixMul F0' (tsumMatrixMul (Un n (γ ^ (p ^ (n + 2 + c'))))
      (fun i k => (γ ^ (p ^ (n + 2 + c'))) • F0 i k)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (ep2 - 1) :=
    hD.trans (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith [le_max_right ep (1/16 : ℝ)]))
  obtain ⟨X, Y, hX, hXn, hY, hYn, hYK, hrel, hτ⟩ := decompletionProductFamily_of_two_le_atEveryPrime hp3 AbsoluteGrothendieck.SenDataFromTilt.WeakDecompletion.weak_decompletion (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)
    I H H' (Un n) _ (m + (n + 2 + c')) F0 F0' d Q b ep2 hH (hUn n) hH'o hH'H hnorm hg0 hl
    hlev hF0m hF0'm h1 h2 hF0b hF0'b hfixF hD2 hReps hcard' hb hep20 hep21 hdet2
  have hd : 0 < d := by
    obtain ⟨q, ⟨hq, -⟩, -⟩ := hReps.2 1 (one_mem _)
    rw [← hcard']; exact Finset.card_pos.mpr ⟨q, hq⟩
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => (hb i).1
  obtain ⟨i0, F', hFm, hF'm, hFF', hF'F, hF'n⟩ :=
    frameColumnsInvertible_holds I d Q b ep2 F0 F0' X hd hF0m hF0'm h1 h2 hF0b hF0'b hX hXn hb1 hep20 hep21 hdet2
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨lam, lg, Λ, hlam, hlgc, hY1, hlg0, hact, hΛt, hlim⟩ :=
    tateBound_frameExtension_atEveryPrime hp3 I H H' (Un n) _ (m + (n + 2 + c') + 2) (d + 1) b F0 X Y hH (hUn n) hH'o hH'H (pow_mem hg0 _) (by omega)
      (AbsoluteGrothendieck.Q2.norm_cyclotomicCharValue_pow_prime_pow_sub_one₂ _ _ 2 (by omega) hlev) hF0m hF0b hb1 hX hXn hY (hYn.trans ((Real.rpow_neg_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hp1.le (by norm_num)))) hYK hrel hτ
  have hX1 : ∀ j j', ‖X j j'‖ ≤ 1 := fun j j' =>
    (norm_entry_le_matrixSupNorm hX j j').trans (hXn.trans
      (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num)))
  obtain ⟨hgb, hgc⟩ := frame_bd hF0m hF0b hb1 hX hX1
  have hL : m + (n + 2 + c') + 2 + 1 = n + (m + c' + 5) := by omega
  rw [hL] at hact hlim
  exact ⟨d, _, _, Λ, lam, lg, i0, F', hgb, hgc, hlam, AbsoluteGrothendieck.Q2.norm_nullColMatrix_pow_prime_sub_one_le (toCzeroMatrixRing Y hY) hYn, hlg0, hact, hΛt, hlim,
    hFm, hF'm, hFF', hF'F, hF'n⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
