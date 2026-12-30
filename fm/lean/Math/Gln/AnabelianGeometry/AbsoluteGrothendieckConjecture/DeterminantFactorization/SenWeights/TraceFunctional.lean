import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.TraceSeries

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top MvPowerSeries
  Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_le_of_pow_dvd {n : ℕ} {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ n ∣ x) :
    ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
  (PadicInt.norm_le_pow_iff_mem_span_pow x n).2 (Ideal.mem_span_singleton.2 h)

theorem dvd_of_norm' {n : ℕ} {x : ℤ_[p]} (h : ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    (p : ℤ_[p]) ^ n ∣ x :=
  Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow x n).1 h)

theorem traceFunctionalCongruence_of_eval (hEV : GroupRingEvaluationRules p) : TraceFunctionalCongruence p := by
  classical
  intro n m hn hm0
  obtain ⟨ζ0, hζ0⟩ := exists_isPrimitiveRoot_prime_pow₂ (p := p) n
  have hio : ∀ k, 1 ≤ k → (rankOneBaseCp p).ι ((traceFunctionalIntValue p n k : ℤ) : ℤ_[p]) = traceFunctionalOnPower p n k := by
    intro k hk
    rw [traceFunctionalOnPower_eq_intValue hn hζ0 hk, map_intCast]
  let g : ℕ → ℝ := fun k => ∑ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], ∑ i ∈ Finset.range n,
    ‖ζ * (ζ - 1)⁻¹‖ * (‖((p : ℂ_[p]) ^ i)⁻¹‖ * ‖ζ ^ p ^ i - 1‖ ^ k)
  have hg0 : ∀ k, 0 ≤ g k := fun k =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hgs : Summable g := summable_sum fun ζ hζ => summable_sum fun i _ =>
    ((summable_geometric_of_lt_one (norm_nonneg _) (small_prim hEV hζ i)).mul_left _).mul_left _
  have hphi : ∀ k, ‖traceFunctionalOnPower p n k‖ ≤ g k := by
    intro k
    unfold traceFunctionalOnPower
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ζ _ => ?_)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => le_of_eq (by simp only [norm_mul, norm_pow])
  have hzn : ∀ k, 1 ≤ k → ‖((traceFunctionalIntValue p n k : ℤ) : ℤ_[p])‖ ≤ g k := by
    intro k hk
    rw [← AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, hio k hk]
    exact hphi k
  have hc0 : ∀ M : Fin 1 →₀ ℕ, M 0 = 0 → coeff M m = 0 := by
    intro M h
    rw [finsupp_fin_one_eq_zero h, coeff_zero_eq_constantCoeff_apply]
    exact hm0
  let f : (Fin 1 →₀ ℕ) → ℤ_[p] := fun M => coeff M m * ((traceFunctionalIntValue p n (M 0) : ℤ) : ℤ_[p])
  have hfb : ∀ M, ‖f M‖ ≤ g (M 0) := by
    intro M
    rcases Nat.eq_zero_or_pos (M 0) with h | h
    · show ‖coeff M m * ((traceFunctionalIntValue p n (M 0) : ℤ) : ℤ_[p])‖ ≤ g (M 0)
      rw [hc0 M h, zero_mul, norm_zero]
      exact hg0 _
    · show ‖coeff M m * ((traceFunctionalIntValue p n (M 0) : ℤ) : ℤ_[p])‖ ≤ g (M 0)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hzn _ h)
  have hfs : Summable f := Summable.of_norm_bounded (hgs.comp_injective finsupp_fin_one_apply_injective) hfb
  refine ⟨∑' M, f M, ?_, ?_⟩
  · have hlin : lin p m 0 = ∑' M : Fin 1 →₀ ℕ,
        (if M = Finsupp.single 0 1 then lin p m 0 else 0) :=
      (tsum_ite_eq (Finsupp.single 0 1) (fun _ => lin p m 0)).symm
    have hs2 : Summable (fun M : Fin 1 →₀ ℕ =>
        if M = Finsupp.single 0 1 then lin p m 0 else 0) := (hasSum_ite_eq _ _).summable
    rw [hlin, ← hfs.tsum_add hs2]
    apply dvd_of_norm'
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le fun M => ?_
    apply norm_le_of_pow_dvd
    show (p : ℤ_[p]) ^ n ∣ coeff M m * ((traceFunctionalIntValue p n (M 0) : ℤ) : ℤ_[p]) +
      (if M = Finsupp.single 0 1 then lin p m 0 else 0)
    rcases Nat.eq_zero_or_pos (M 0) with h | h
    · have hM : M ≠ Finsupp.single 0 1 := fun e => by rw [finsupp_fin_one_eq_single_iff] at e; omega
      rw [hc0 M h, zero_mul, if_neg hM, add_zero]
      exact dvd_zero _
    · have hd := map_dvd (Int.castRingHom ℤ_[p]) (pow_dvd_traceFunctionalIntValue_add (p := p) n (M 0) h)
      simp only [eq_intCast, Int.cast_pow, Int.cast_natCast, Int.cast_add, Int.cast_ite,
        Int.cast_one, Int.cast_zero] at hd
      by_cases h1 : M 0 = 1
      · have hM : M = Finsupp.single 0 1 := finsupp_fin_one_eq_single_iff.2 h1
        rw [if_pos h1] at hd
        rw [if_pos hM]
        have e : lin p m 0 = coeff M m := by rw [hM]; rfl
        rw [e, show coeff M m * ((traceFunctionalIntValue p n (M 0) : ℤ) : ℤ_[p]) + coeff M m =
          coeff M m * (((traceFunctionalIntValue p n (M 0) : ℤ) : ℤ_[p]) + 1) by ring]
        exact dvd_mul_of_dvd_right hd _
      · have hM : M ≠ Finsupp.single 0 1 := fun e => h1 (finsupp_fin_one_eq_single_iff.1 e)
        rw [if_neg h1, add_zero] at hd
        rw [if_neg hM, add_zero]
        exact dvd_mul_of_dvd_right hd _
  · show (rankOneBaseCp p).ι (∑' M, f M) = _
    rw [hfs.map_tsum (rankOneBaseCp p).ι (rankOneBaseCp p).ι_cont, traceFunctional_eq_tsum hEV m]
    refine tsum_congr fun M => ?_
    show (rankOneBaseCp p).ι (coeff M m * ((traceFunctionalIntValue p n (M 0) : ℤ) : ℤ_[p])) = _
    rw [map_mul]
    rcases Nat.eq_zero_or_pos (M 0) with h | h
    · rw [hc0 M h, map_zero, zero_mul, zero_mul]
    · rw [hio _ h]

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
