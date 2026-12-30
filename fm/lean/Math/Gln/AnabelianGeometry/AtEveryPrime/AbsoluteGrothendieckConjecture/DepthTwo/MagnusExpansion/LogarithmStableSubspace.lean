import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LogarithmStableSubspace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Est
variable {J : Type} [Fintype J] [Nonempty J]

theorem add_two_mul_inv_prime_sq_pow_le_two_thirds (k : ℕ) : ((k : ℝ) + 2) * (((p : ℝ) ^ 2)⁻¹) ^ (k + 1) ≤ 2 / 3 := by
  have h0 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h1 : ((k : ℝ) + 2) ≤ 2 * 3 ^ k := by exact_mod_cast h2c_nat k
  have h2 : (3 : ℝ) ^ (k + 1) ≤ ((p : ℝ) ^ 2) ^ (k + 1) :=
    pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  have h3 : (0 : ℝ) < ((p : ℝ) ^ 2) ^ (k + 1) := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ h3]
  calc (k : ℝ) + 2 ≤ 2 * 3 ^ k := h1
    _ = 2 / 3 * 3 ^ (k + 1) := by ring
    _ ≤ 2 / 3 * ((p : ℝ) ^ 2) ^ (k + 1) := by gcongr

theorem logSeriesHigherTerms_contraction_on_inv_prime_sq_ball (T X : nullColMatrix ℂ_[p] J) (hT : ‖T‖ ≤ ((p : ℝ) ^ 2)⁻¹)
    (hX : ‖X‖ ≤ ((p : ℝ) ^ 2)⁻¹) : ‖logSeriesHigherTerms p T - logSeriesHigherTerms p X‖ ≤ 2 / 3 * ‖T - X‖ := by
  have hr0 : (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
  have hr1 : ((p : ℝ) ^ 2)⁻¹ < 1 := AbsoluteGrothendieck.Q2.inv_prime_sq_le_inv_prime.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have hs : ∀ Z : nullColMatrix ℂ_[p] J, ‖Z‖ ≤ ((p : ℝ) ^ 2)⁻¹ →
      Summable fun k : ℕ => nullColScalarMatrix (logSeriesCoeff (p := p) (k + 1)) * Z ^ (k + 2) := fun Z hZ =>
    (summable_nat_add_iff 1).mpr (h2c_Lam_summable p hr0 hr1 Z hZ)
  unfold logSeriesHigherTerms
  rw [← (hs T hT).tsum_sub (hs X hX)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
  rw [← mul_sub]
  calc ‖nullColScalarMatrix (logSeriesCoeff (p := p) (k + 1)) * (T ^ (k + 2) - X ^ (k + 2))‖
      ≤ ‖(nullColScalarMatrix (logSeriesCoeff (p := p) (k + 1)) : nullColMatrix ℂ_[p] J)‖ * ‖T ^ (k + 2) - X ^ (k + 2)‖ :=
        norm_mul_le _ _
    _ ≤ ((k : ℝ) + 2) * ((((p : ℝ) ^ 2)⁻¹) ^ (k + 1) * ‖T - X‖) := by
        refine mul_le_mul ?_ (h2c_pow_sub p hr0 T X hT hX (k + 1)) (norm_nonneg _) (by positivity)
        refine (norm_nullColScalarMatrix_le_norm _).trans ((h2c_lam_le p (k + 1)).trans (le_of_eq ?_))
        push_cast; ring
    _ = (((k : ℝ) + 2) * (((p : ℝ) ^ 2)⁻¹) ^ (k + 1)) * ‖T - X‖ := by ring
    _ ≤ 2 / 3 * ‖T - X‖ := by gcongr; exact add_two_mul_inv_prime_sq_pow_le_two_thirds p k

end Est

theorem logStableImpPowStable_holds_atEveryPrime : logStableImpPowStableAtEveryPrime p := by
  intro J _ _ Y1 Λ hp2 hY2 hlim S hSΛ c hc a
  have hY := hY2.trans AbsoluteGrothendieck.Q2.inv_prime_sq_le_inv_prime
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  set T := Y1 - 1 with hTdef
  have hT1 : ‖T‖ < 1 := lt_of_le_of_lt hY hr1
  have hne : (𝓝[≠] (0 : ℤ_[p])).NeBot := by
    have ht : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ (n + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have hpn : ‖(p : ℤ_[p])‖ < 1 := by rw [PadicInt.norm_p]; exact hr1
        exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpn).comp (tendsto_add_atTop_nat 1)
      · exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    exact ht.neBot
  have hΛ : Λ = matrixLogSeries T := by
    have h1 := tendsto_matrixPadicPow_diffQuotient_log (p := p) Y1 hT1
    have hd : Tendsto (fun _ : ℤ_[p] => ‖Λ - matrixLogSeries T‖) (𝓝[≠] 0) (𝓝 0) := by
      have h2 := h1.add hlim
      rw [zero_add] at h2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h2
      have := norm_sub_le (nullColScalarMatrix (((x : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y1 x - 1) - matrixLogSeries T)
        (nullColScalarMatrix (((x : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y1 x - 1) - Λ)
      rw [sub_sub_sub_cancel_left] at this
      exact this
    have := tendsto_nhds_unique tendsto_const_nhds hd
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hLT : Λ = T + logSeriesHigherTerms p T := by rw [hΛ]; exact h2c_Lam_eq p hr0 hr1 T hY
  have hΛn : ‖Λ‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by rw [hΛ]; exact (matrixLogSeries_norm T hY).trans hY2
  have hΛF : Λ ∈ matricesMappingInto p S c := ⟨hSΛ, hc⟩
  let X : ℕ → nullColMatrix ℂ_[p] J := fun n => Nat.rec 0 (fun _ Xn => Λ - logSeriesHigherTerms p Xn) n
  have hX0 : X 0 = 0 := rfl
  have hXs : ∀ n, X (n + 1) = Λ - logSeriesHigherTerms p (X n) := fun n => rfl
  have hind : ∀ n, X n ∈ matricesMappingInto p S c ∧ ‖X n‖ ≤ ((p : ℝ) ^ 2)⁻¹ ∧
      ‖X n - T‖ ≤ (2 / 3 : ℝ) ^ n * ‖T‖ := by
    intro n
    induction n with
    | zero =>
      rw [hX0]
      exact ⟨matricesMappingInto_zero p S c, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hD := logSeriesHigherTerms_contraction_on_inv_prime_sq_ball p T (X n) hY2 h2
      have hD0 := logSeriesHigherTerms_contraction_on_inv_prime_sq_ball p (X n) 0 h2 (by simp)
      rw [logSeriesHigherTerms_zero, sub_zero, sub_zero] at hD0
      refine ⟨?_, ?_, ?_⟩
      · rw [hXs]
        exact matricesMappingInto_sub p S c hΛF (logSeriesHigherTerms_mem p S c h1)
      · rw [hXs]
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hΛn ?_)
        rw [norm_neg]
        calc ‖logSeriesHigherTerms p (X n)‖ ≤ 2 / 3 * ‖X n‖ := hD0
          _ ≤ 1 * ((p : ℝ) ^ 2)⁻¹ := by gcongr; all_goals norm_num
          _ = _ := one_mul _
      · rw [hXs]
        have e : Λ - logSeriesHigherTerms p (X n) - T = logSeriesHigherTerms p T - logSeriesHigherTerms p (X n) := by
          rw [hLT]; abel
        rw [e, pow_succ]
        calc ‖logSeriesHigherTerms p T - logSeriesHigherTerms p (X n)‖ ≤ 2 / 3 * ‖T - X n‖ := hD
          _ = 2 / 3 * ‖X n - T‖ := by rw [norm_sub_rev]
          _ ≤ 2 / 3 * ((2 / 3 : ℝ) ^ n * ‖T‖) := by gcongr
          _ = (2 / 3 : ℝ) ^ n * (2 / 3) * ‖T‖ := by ring
  have hXT : Tendsto X atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * ‖T‖) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1)).mul_const ‖T‖
      rwa [zero_mul] at this
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hind n).2.2) hg
  have hTF : T ∈ matricesMappingInto p S c :=
    (matricesMappingInto_closed p S c).mem_of_tendsto hXT (Eventually.of_forall fun n => (hind n).1)
  have hsub := binomialSeriesEval_sub_one (p := p) (padicScalarMatrixHom (J := J)) (fun x => padicScalarMatrixHom_le_one x) hT1 a
  have hmem : matrixPadicPow p Y1 a - 1 ∈ matricesMappingInto p S c := by
    rw [matrixPadicPow_eq_binomialSeriesEval, ← hTdef, hsub]
    exact matricesMappingInto_tsum p S c _ fun k => matricesMappingInto_scal p S c _ (matricesMappingInto_pow p S c hTF k)
  have := hmem.2
  rw [h2c_app_sub, h2c_app_one] at this
  exact this

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
