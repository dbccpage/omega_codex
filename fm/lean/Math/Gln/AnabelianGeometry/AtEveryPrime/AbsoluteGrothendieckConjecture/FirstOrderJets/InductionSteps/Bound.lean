import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.InductionSteps.Bound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Bound


namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorTraceBound.Ba AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂ Filter Topology

noncomputable section

theorem augmentationQuotientBound_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : AugmentationQuotientBoundAtEveryPrime p := by
  have hMAG := senBound_magnusExpansion_holds p
  have hyp223 := derivativeNaturality_holds₂ p
  intro H0 F _ _ _ _ _ _ ρ R0 b0 V j hB hVn hVo
  obtain ⟨μ0, hμ0⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds_atEveryPrime p H0 F ρ R0 b0 hB
  obtain ⟨e, he⟩ := hB.2.2.1 V hVo hVn
  have : V.FiniteIndex := ⟨by rw [he]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h, s, hsV, hsN⟩ := exists_generators_le_closure_sup_open p b0 hB.2.2.1 hB.2.2.2.1 V
  obtain ⟨C, hC0, hC⟩ := @augmentationPowerInclusion₂ p _ F _ V hVn e h j he
  obtain ⟨c0, hc0⟩ := wordDerivativeNormBound_holds_atEveryPrime p (senBound_wordMatrixIntegralCocycle_holds_atEveryPrime p) (polynomialFunctionsSpan_holds p) H0 F ρ R0 b0 μ0 hB hμ0
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, C ≤ p ^ c1 := ⟨C, (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le⟩
  refine ⟨(c1 : ℝ) + c0 + 1, ?_⟩
  intro k N _ _ _ hNo hNV hcomm hpow R b μ ν hfree hmag hν H B Θ hHo hHle hequi hrep hder
  have hcont := continuous_cosetMagnusCoordinate p hmag hν hNo
  have hspan := span_range_cosetMagnusCoordinate_eq_top p hmag hν
  have hdiv : ∀ (a : ℕ) (l : List F) i, a * (C * p ^ k) ≤ l.length →
      (p : ℤ_[p]) ^ a ∣ dif l fun y => ν y i := fun a l i ha =>
    hC k N s inferInstance hNV hsV (hsN N hNo hNV) hcomm hpow
      (fun y => ν y i) (fun l hl hlen y => dif_cosetMagnusCoordinate_eq_zero p hmag hν i l hl hlen y) a l ha
  obtain ⟨cc, hcc0, hcc1, hccp, hUUmat, Th, hThmat, hThn, hThder⟩ := hc0 (k + c1)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcc : cc ≠ 0 := norm_pos_iff.mp hcc0
  have hMpos : 0 < C * p ^ k := Nat.mul_pos hC0 (pow_pos (Fact.out : p.Prime).pos k)
  have hMn : C * p ^ k ≤ p ^ (k + c1) := by
    rw [pow_add, mul_comm (p ^ k)]
    exact Nat.mul_le_mul_right _ hc1
  have hyp213 := fun i => hMAG F R0 b0 μ0 hB.2.2.1 hB.2.2.2.1 hμ0 (fun y => ν y i) (hcont i)
    (tendsto_iteratedDifference_cofinite_zero p b0 _ _ (fun a l hl => hdiv a l i hl))
  set L : (F ⧸ N) × W0 R j → List (Fin R0) → ℂ_[p] :=
    fun i w => padicIntToComplexPadic p (dif (bw b0 w) (fun y => ν y i)) / cc ^ w.length with hLdef
  have hLb : ∀ i w, ‖L i w‖ ≤ p := by
    intro i w
    rw [hLdef, norm_div, norm_pow, div_le_iff₀ (pow_pos hcc0 _)]
    exact (norm_padicIntToComplexPadic_le p _).trans (padicInt_norm_le_mul_pow_of_dvd p _ ‖cc‖ (norm_nonneg _) hcc1.le _ (k + c1) _ hMpos hMn
      hccp (fun a ha => hdiv a _ i (by simpa [bw] using ha)))
  have hequiv : ∀ σ ∈ H, isNullColMatrix (ScaledWordBasisMatrix p (rankOneBaseCp p).ι cc ρ b0 μ0 σ) ∧ ∀ i w,
      ∑' w', L i w' * ScaledWordBasisMatrix p (rankOneBaseCp p).ι cc ρ b0 μ0 σ w' w = ∑ i', repMatrixComplexPadic p B σ i i' * σ • L i' w :=
    fun σ hσ => ⟨hUUmat σ (hHle hσ), fun i w =>
      tsum_dif_div_pow_mul_UU_eq p ρ b0 μ0 ν H hHle B cc hcc hequi (fun i l => (hyp213 i).2 l) σ hσ i w⟩
  have hNat := hyp223 (List (Fin R0)) ((F ⧸ N) × W0 R j) H H0 H (ScaledWordBasisMatrix p (rankOneBaseCp p).ι cc ρ b0 μ0)
    (repMatrixComplexPadic p B) Th Θ L p hHo hHle le_rfl hLb hThmat hequiv hThder hder
  have hbound : ∀ y i, ‖∑ j', Θ i j' * padicIntToComplexPadic p (ν y j')‖ ≤
      (p : ℝ) * (p : ℝ) ^ (((k + c1 : ℕ) : ℝ) + c0) := by
    intro y i
    set u : List (Fin R0) → ℂ_[p] := fun w => padicIntToComplexPadic p (μ0 y w) * cc ^ w.length with hudef
    have hu1 : ∀ w, ‖u w‖ ≤ ‖cc‖ ^ w.length := by
      intro w
      rw [hudef, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (norm_padicIntToComplexPadic_le_one p _)
    have hu2 : ∀ w, ‖u w‖ ≤ 1 := fun w => (hu1 w).trans (pow_le_one₀ (norm_nonneg _) hcc1.le)
    have huc : tendstoZeroCofinite p u := squeeze_zero_norm hu1 (pow_len _ (norm_nonneg _) hcc1)
    have e1 := hNat u huc i
    have e2 : ∀ j', ∑' w, L j' w * u w = padicIntToComplexPadic p (ν y j') := fun j' =>
      tsum_dif_div_pow_mul_eq_apply p b0 μ0 (fun y => ν y j') cc hcc y ((hyp213 j').1 y)
    simp only [e2] at e1
    rw [e1]
    have hT : ∀ w, ‖infiniteMatrixMulVec p Th u w‖ ≤ (p : ℝ) ^ (((k + c1 : ℕ) : ℝ) + c0) := by
      intro w
      refine ultrametric_norm_tsum_le_of_forall_le₂ _ (by positivity) fun w' => ?_
      rw [norm_mul]
      calc ‖Th w w'‖ * ‖u w'‖ ≤ matrixSupNorm Th * 1 :=
            mul_le_mul (norm_entry_le_matrixSupNorm₂ p Th hThmat w w') (hu2 w') (norm_nonneg _)
              ((norm_nonneg _).trans (norm_entry_le_matrixSupNorm₂ p Th hThmat w w))
        _ ≤ _ := by rw [mul_one]; exact hThn
    refine ultrametric_norm_tsum_le_of_forall_le₂ _ (by positivity) fun w => ?_
    rw [norm_mul]
    exact mul_le_mul (hLb i w) (hT w) (norm_nonneg _) hp0.le
  intro i i'
  have e : (p : ℝ) ^ ((k : ℝ) + ((c1 : ℝ) + c0 + 1)) = (p : ℝ) * (p : ℝ) ^ (((k + c1 : ℕ) : ℝ) + c0) := by
    rw [show (k : ℝ) + ((c1 : ℝ) + c0 + 1) = (((k + c1 : ℕ) : ℝ) + c0) + 1 by push_cast; ring,
      Real.rpow_add_one hp0.ne', mul_comm]
  rw [e]
  exact span_conclude p Θ ν hspan _ (by positivity) hbound i i'

end

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps
