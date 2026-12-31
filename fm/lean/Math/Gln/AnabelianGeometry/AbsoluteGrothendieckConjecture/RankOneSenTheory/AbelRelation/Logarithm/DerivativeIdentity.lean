import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Logarithm.Series
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalLogarithm.AdditionFormula

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Log MvPowerSeries Filter Topology

noncomputable section

variable {K : Type} [Field K] [CharZero K]

theorem coeff_u_pow (n a : ℕ) :
    coeff (oneVarExponent a) ((oneAddXSeries : MvPowerSeries (Fin 1) K) ^ n) = (n.choose a : K) := by
  classical
  rw [oneAddXSeries, add_comm, add_pow, map_sum]
  simp only [one_pow, mul_one]
  rw [Finset.sum_eq_single a]
  · rw [← map_natCast (C (σ := Fin 1) (R := K)), coeff_mul_C, coeff_X_pow, if_pos rfl, one_mul]
  · intro j _ hj
    rw [← map_natCast (C (σ := Fin 1) (R := K)), coeff_mul_C, coeff_X_pow, if_neg, zero_mul]
    intro he
    exact hj ((oneVarExponent_inj a j).1 he).symm
  · intro ha
    rw [Finset.mem_range, not_lt] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem log_coeff_antidiagonal_identity (m i : ℕ) :
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i, ((m + 1).choose q.1 : K) *
        (((q.2 + (m + 1)).choose (m + 1) : K) *
          ((-1 : K) ^ (q.2 + (m + 1) + 1) / ((q.2 + (m + 1) : ℕ) : K))) =
      if i = 0 then (-1 : K) ^ m / ((m + 1 : ℕ) : K) else 0 := by
  have h := congrArg (coeff (oneVarExponent i)) (u_pow_hasse_L (K := K) m)
  rw [coeff_mul, sum_antidiag (oneVarExponent i) (fun a b => coeff a ((oneAddXSeries : MvPowerSeries (Fin 1) K) ^ (m + 1)) *
    coeff b (seriesHasseDeriv (m + 1) (logOneAddSeries : MvPowerSeries (Fin 1) K))), coeff_C] at h
  simp only [oneVarExponent_zero_apply] at h
  have hr : (if oneVarExponent i = 0 then (-1 : K) ^ m / ((m + 1 : ℕ) : K) else 0) =
      if i = 0 then (-1 : K) ^ m / ((m + 1 : ℕ) : K) else 0 := by
    simp [oneVarExponent]
  rw [← hr, ← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_u_pow, seriesHasseDeriv_coeff, L_coeff, ← oneVarExponent_add]
  simp only [oneVarExponent_zero_apply]
  rw [if_neg (by omega)]

section Padic

variable {p : ℕ} [Fact p.Prime]

theorem scaledLogCoeff_antidiagonal_identity (m i : ℕ) :
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i, ((m + 1).choose q.1 : ℚ_[p]) * (p : ℚ_[p]) ^ q.1 *
        (((q.2 + (m + 1)).choose (m + 1) : ℚ_[p]) * scaledLogCoeff p (q.2 + m)) =
      if i = 0 then scaledLogCoeff p m else 0 := by
  have h0 := log_coeff_antidiagonal_identity (K := ℚ_[p]) m i
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i, ((m + 1).choose q.1 : ℚ_[p]) *
        (p : ℚ_[p]) ^ q.1 * (((q.2 + (m + 1)).choose (m + 1) : ℚ_[p]) * scaledLogCoeff p (q.2 + m)) =
      (p : ℚ_[p]) ^ (i + m) * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i,
        ((m + 1).choose q.1 : ℚ_[p]) * (((q.2 + (m + 1)).choose (m + 1) : ℚ_[p]) *
          ((-1 : ℚ_[p]) ^ (q.2 + (m + 1) + 1) / ((q.2 + (m + 1) : ℕ) : ℚ_[p]))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hq' : i = q.1 + q.2 := hq.symm
    have hn : ((q.2 + (m + 1) : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (by omega : q.2 + (m + 1) ≠ 0)
    have hn2 : ((q.2 : ℚ_[p]) + (m : ℚ_[p]) + 1) ≠ 0 := by
      have := hn; push_cast at this; convert this using 1; ring
    unfold scaledLogCoeff
    rw [hq']
    push_cast at hn ⊢
    field_simp
    ring
  rw [e, h0]
  split_ifs with hi
  · subst hi
    unfold scaledLogCoeff
    have hn : ((m + 1 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    push_cast at hn ⊢
    field_simp
    ring
  · rw [mul_zero]

def logDerivTruncation (p : ℕ) [Fact p.Prime] (K j : ℕ) : Polynomial ℤ_[p] :=
  ∑ b ∈ Finset.range (K - j),
    Polynomial.C (scaledLogCoeffInt p (b + j) * ((b + (j + 1)).choose (j + 1) : ℤ_[p])) * Polynomial.X ^ b

theorem logDerivTruncation_coeff (K j b : ℕ) :
    (logDerivTruncation p K j).coeff b =
      if b < K - j then scaledLogCoeffInt p (b + j) * ((b + (j + 1)).choose (j + 1) : ℤ_[p]) else 0 := by
  classical
  rw [logDerivTruncation, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem coeff_one_add_C_mul_X_pow (n a : ℕ) :
    ((1 + Polynomial.C (p : ℤ_[p]) * Polynomial.X) ^ n).coeff a = (n.choose a : ℤ_[p]) * (p : ℤ_[p]) ^ a := by
  classical
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow]
  have e : ∀ k, (Polynomial.C ((p : ℤ_[p]) ^ k) * Polynomial.X ^ k * ((n.choose k : ℕ) : Polynomial ℤ_[p])) =
      Polynomial.C ((p : ℤ_[p]) ^ k * (n.choose k : ℤ_[p])) * Polynomial.X ^ k := by
    intro k
    rw [← Polynomial.C_eq_natCast, Polynomial.C_mul]
    ring
  simp only [e, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with ha
  · ring
  · rw [Finset.mem_range, not_lt] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem one_add_pX_pow_mul_trunc_congr (M K0 : ℕ) (hK0 : ∀ k, K0 ≤ k → ‖scaledLogCoeff p k‖ ≤ (p : ℝ) ^ (-(M : ℤ)))
    (K : ℕ) (hK : K0 ≤ K) (j : ℕ) (hj : j < K) :
    Polynomial.C ((p : ℤ_[p]) ^ M) ∣
      (1 + Polynomial.C (p : ℤ_[p]) * Polynomial.X) ^ (j + 1) * logDerivTruncation p K j -
        Polynomial.C (scaledLogCoeffInt p j) := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [← padicInt_norm_le_zpow_iff_pow_dvd, PadicInt.norm_def, Polynomial.coeff_sub, Polynomial.coeff_mul,
    Polynomial.coeff_C, PadicInt.coe_sub, PadicInt.coe_sum]
  have hH := scaledLogCoeff_antidiagonal_identity (p := p) j i
  have e : (((if i = 0 then scaledLogCoeffInt p j else 0 : ℤ_[p])) : ℚ_[p]) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i, ((j + 1).choose q.1 : ℚ_[p]) * (p : ℚ_[p]) ^ q.1 *
        (((q.2 + (j + 1)).choose (j + 1) : ℚ_[p]) * scaledLogCoeff p (q.2 + j)) := by
    rw [hH]; split_ifs <;> simp [scaledLogCoeffInt_coe]
  rw [e, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q hq => ?_
  rw [coeff_one_add_C_mul_X_pow, logDerivTruncation_coeff]
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  split_ifs with hb
  · rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul, scaledLogCoeffInt_coe]
    push_cast
    rw [mul_comm (scaledLogCoeff p (q.2 + j)), sub_self, norm_zero]
    positivity
  · rw [PadicInt.coe_mul, PadicInt.coe_zero, mul_zero, zero_sub, norm_neg]
    have hk : K0 ≤ q.2 + j := by omega
    have h1 := hK0 _ hk
    have hc1 : ‖((j + 1).choose q.1 : ℚ_[p])‖ ≤ 1 := by
      exact_mod_cast Padic.norm_int_le_one ((j + 1).choose q.1 : ℤ)
    have hc2 : ‖(((q.2 + (j + 1)).choose (j + 1)) : ℚ_[p])‖ ≤ 1 := by
      exact_mod_cast Padic.norm_int_le_one (((q.2 + (j + 1)).choose (j + 1)) : ℤ)
    have hp1 : ‖(p : ℚ_[p]) ^ q.1‖ ≤ 1 := by
      rw [norm_pow, Padic.norm_p]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le))
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖((j + 1).choose q.1 : ℚ_[p])‖ * ‖(p : ℚ_[p]) ^ q.1‖ *
          (‖(((q.2 + (j + 1)).choose (j + 1)) : ℚ_[p])‖ * ‖scaledLogCoeff p (q.2 + j)‖)
        ≤ 1 * 1 * (1 * (p : ℝ) ^ (-(M : ℤ))) := by gcongr
      _ = (p : ℝ) ^ (-(M : ℤ)) := by ring

variable {h : ℕ}

theorem algebraMap_padicInt_series_eq_C (a : ℤ_[p]) : algebraMap ℤ_[p] (padicIntMvPowerSeries p h) a = C a := rfl

theorem logDerivTruncation_succ (K j : ℕ) (hj : j ≤ K) :
    logDerivTruncation p (K + 1) j = logDerivTruncation p K j +
      Polynomial.C (scaledLogCoeffInt p K * ((K + 1).choose (j + 1) : ℤ_[p])) * Polynomial.X ^ (K - j) := by
  unfold logDerivTruncation
  rw [show K + 1 - j = (K - j) + 1 by omega, Finset.sum_range_succ,
    show K - j + j = K by omega, show K - j + (j + 1) = K + 1 by omega]

theorem logDerivTruncation_self (K : ℕ) : logDerivTruncation p K K = 0 := by
  unfold logDerivTruncation; simp

theorem taylor_logDerivTruncation (K : ℕ) (s b : padicIntMvPowerSeries p h) :
    scaledLogPartialSum p K (s + b) = scaledLogPartialSum p K s +
      ∑ j ∈ Finset.range K, b ^ (j + 1) * Polynomial.aeval s (logDerivTruncation p K j) := by
  induction K with
  | zero => simp [scaledLogPartialSum]
  | succ K ih =>
    have e1 : ∑ j ∈ Finset.range (K + 1), b ^ (j + 1) * Polynomial.aeval s (logDerivTruncation p (K + 1) j) =
        ∑ j ∈ Finset.range K, b ^ (j + 1) * Polynomial.aeval s (logDerivTruncation p K j) +
          ∑ j ∈ Finset.range (K + 1), b ^ (j + 1) *
            (C (scaledLogCoeffInt p K * ((K + 1).choose (j + 1) : ℤ_[p])) * s ^ (K - j)) := by
      have hK' : ∑ j ∈ Finset.range K, b ^ (j + 1) * Polynomial.aeval s (logDerivTruncation p K j) =
          ∑ j ∈ Finset.range (K + 1), b ^ (j + 1) * Polynomial.aeval s (logDerivTruncation p K j) := by
        rw [Finset.sum_range_succ, logDerivTruncation_self, map_zero, mul_zero, add_zero]
      rw [hK', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [logDerivTruncation_succ K j (by omega), map_add, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, algebraMap_padicInt_series_eq_C, mul_add]
    have e2 : (s + b) ^ (K + 1) = s ^ (K + 1) +
        ∑ j ∈ Finset.range (K + 1), b ^ (j + 1) * (((K + 1).choose (j + 1) : padicIntMvPowerSeries p h) * s ^ (K - j)) := by
      rw [add_comm s b, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show K + 1 - (j + 1) = K - j by omega]
      ring
    have hQ : ∀ x : padicIntMvPowerSeries p h, scaledLogPartialSum p (K + 1) x = scaledLogPartialSum p K x + C (scaledLogCoeffInt p K) * x ^ (K + 1) := by
      intro x; simp only [scaledLogPartialSum, Finset.sum_range_succ]
    rw [hQ, hQ, ih, e1, e2]
    simp only [map_mul, map_natCast]
    rw [mul_add, Finset.mul_sum]
    have e3 : ∀ j ∈ Finset.range (K + 1), C (scaledLogCoeffInt p K) *
        (b ^ (j + 1) * (((K + 1).choose (j + 1) : padicIntMvPowerSeries p h) * s ^ (K - j))) =
        b ^ (j + 1) * (C (scaledLogCoeffInt p K) * ((K + 1).choose (j + 1) : padicIntMvPowerSeries p h) * s ^ (K - j)) :=
      fun j _ => by ring
    rw [Finset.sum_congr rfl e3]
    ring

theorem scaledLogPartialSum_add (M K0 : ℕ) (hK0 : ∀ k, K0 ≤ k → ‖scaledLogCoeff p k‖ ≤ (p : ℝ) ^ (-(M : ℤ)))
    (K : ℕ) (hK : K0 ≤ K) (y1 y2 : padicIntMvPowerSeries p h) :
    ∃ w : padicIntMvPowerSeries p h, scaledLogPartialSum p K (y1 + y2 + C (p : ℤ_[p]) * y1 * y2) -
      scaledLogPartialSum p K y1 - scaledLogPartialSum p K y2 = C ((p : ℤ_[p]) ^ M) * w := by
  classical
  have hG' : ∀ j : ℕ, ∃ g : padicIntMvPowerSeries p h, j < K → (1 + C (p : ℤ_[p]) * y1) ^ (j + 1) *
      Polynomial.aeval y1 (logDerivTruncation p K j) = C (scaledLogCoeffInt p j) + C ((p : ℤ_[p]) ^ M) * g := by
    intro j
    by_cases hj : j < K
    · obtain ⟨G, hG⟩ := one_add_pX_pow_mul_trunc_congr (p := p) M K0 hK0 K hK j hj
      refine ⟨Polynomial.aeval y1 G, fun _ => ?_⟩
      have := congrArg (Polynomial.aeval y1) hG
      simp only [map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
        algebraMap_padicInt_series_eq_C] at this
      rw [map_pow]
      linear_combination this
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose g hg using hG'
  refine ⟨∑ j ∈ Finset.range K, y2 ^ (j + 1) * g j, ?_⟩
  have e : y1 + y2 + C (p : ℤ_[p]) * y1 * y2 = y1 + y2 * (1 + C (p : ℤ_[p]) * y1) := by ring
  rw [e, taylor_logDerivTruncation]
  have e4 : ∀ j ∈ Finset.range K, (y2 * (1 + C (p : ℤ_[p]) * y1)) ^ (j + 1) *
      Polynomial.aeval y1 (logDerivTruncation p K j) =
      C (scaledLogCoeffInt p j) * y2 ^ (j + 1) + C ((p : ℤ_[p]) ^ M) * (y2 ^ (j + 1) * g j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mul_pow, mul_assoc, hg j hj]
    ring
  rw [Finset.sum_congr rfl e4, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold scaledLogPartialSum
  ring

end Padic

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
