import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.UnipotentDerivative

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem senDeriv_unipotentRepTwo_log_eq_one (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (l : padicInertiaSubgroup p → ℤ_[p])
    (hlog : ∀ σ ∈ H, padicIntToComplexPadic p (l σ) = padicLogSeries p (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)))
    (Θ2 : Fin 2 → Fin 2 → ℂ_[p]) (hΘ : isSenDerivMatrix p H (repMatrixComplexPadic p (unipotentRepTwo l)) Θ2) :
    Θ2 1 0 = 1 := by
  set e : Fin 2 → ℂ_[p] := ![1, 0] with he
  set w : Fin 2 → ℂ_[p] := ![0, 1] with hw
  have hρ : ∀ σ : padicInertiaSubgroup p, semilinearMatrixAction p (repMatrixComplexPadic p (unipotentRepTwo l)) σ e = ![1, padicIntToComplexPadic p (l σ)] := by
    intro σ
    funext i
    fin_cases i <;> simp [semilinearMatrixAction, tsum_fintype, Fin.sum_univ_two, repMatrixComplexPadic, unipotentRepTwo, he, inertia_smul_one₂, inertia_smul_zero₂]
  have hD : hasSenDerivAt p H (repMatrixComplexPadic p (unipotentRepTwo l)) e w := by
    refine ⟨tendstoZeroCofinite_fin₂ _, H, hH, le_rfl, fun σ hσ h1 => ?_, ?_⟩
    · rw [hρ σ]
      have h0 : padicIntToComplexPadic p (l σ) = 0 := by
        have hc : inertiaCyclotomicCharVal p σ = 1 := by
          show ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1
          rw [h1]
          rfl
        rw [hlog σ hσ, hc, AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_one, padicLogSeries_one]
      funext i
      fin_cases i <;> simp [he, h0]
    · have ht : Tendsto (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ))
          (𝓝[{σ | σ ∈ H ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝 1) :=
        AbsoluteGrothendieck.SenDataFromTilt.J.tendsto_coe_inertiaCyclotomicCharVal_one.mono_left nhdsWithin_le_nhds
      have ht0 : Tendsto (fun σ : padicInertiaSubgroup p => 2 * ‖(1 : ℂ_[p])‖ * ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1‖)
          (𝓝[{σ | σ ∈ H ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝 0) := by
        have h := ((ht.sub_const 1).norm).const_mul (2 * ‖(1 : ℂ_[p])‖)
        rw [sub_self, norm_zero, mul_zero] at h
        exact h
      refine squeeze_zero' (Eventually.of_forall fun σ => ?_) ?_ ht0
      · unfold vectorSupNorm
        exact Real.iSup_nonneg fun i => norm_nonneg _
      filter_upwards [self_mem_nhdsWithin,
        ht (Metric.closedBall_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))] with σ hσ hb
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hb
      have hne : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1 ≠ 0 :=
        sub_ne_zero.2 (AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ fun h => hσ.2 (Units.val_eq_one.1 h))
      have hq := norm_inv_mul_padicLogSeries_sub_le (p := p) 1 ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) hne hb
      unfold vectorSupNorm
      apply ciSup_le
      intro i
      rw [hρ σ, cyclotomicCharCp_eq_iota_cyclotomicChar]
      fin_cases i
      · simp [he, hw]
      · simpa [he, hw, hlog σ hσ.1] using hq
  have h := congrFun (hΘ.1 e w (tendstoZeroCofinite_fin₂ e) hD) 1
  simp [infiniteMatrixMulVec, tsum_fintype, Fin.sum_univ_two, he, hw] at h
  exact h.symm

def projZeroTwoMatrix : Fin 2 → Fin 3 → ℤ_[p] := ![![1, 0, 0], ![0, 0, 1]]

theorem senDeriv_unipotentRepThree_eq_two (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (g l : padicInertiaSubgroup p → ℤ_[p]) (Θ : Fin 3 → Fin 3 → ℂ_[p])
    (hΘ : isSenDerivMatrix p H (repMatrixComplexPadic p (unipotentRepThree g l)) Θ) (Θ2 : Fin 2 → Fin 2 → ℂ_[p])
    (hΘ2 : isSenDerivMatrix p H (repMatrixComplexPadic p (unipotentRepTwo l)) Θ2) : Θ 2 0 = Θ2 1 0 := by
  have h := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p (Fin 3) (Fin 2) H H H (repMatrixComplexPadic p (unipotentRepThree g l))
    (repMatrixComplexPadic p (unipotentRepTwo l)) Θ Θ2 projZeroTwoMatrix hH le_rfl le_rfl ?_ hΘ hΘ2 1 0
  · simpa [projZeroTwoMatrix, Fin.sum_univ_three, Fin.sum_univ_two, AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_zero,
      AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_one] using h
  · intro σ _ j i
    fin_cases j <;> fin_cases i <;>
      simp [projZeroTwoMatrix, unipotentRepThree, unipotentRepTwo, repMatrixComplexPadic, Fin.sum_univ_three, Fin.sum_univ_two,
        AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_zero, AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_one]

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
