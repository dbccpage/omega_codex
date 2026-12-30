import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Norm

namespace AbsoluteGrothendieck.SenOperatorRankOne.Inst

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology Finsupp

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one₂ (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) : ‖ζ - 1‖ < 1 := by
  have hord : orderOf ζ ∣ p ^ n := orderOf_dvd_of_pow_eq_one hζ
  obtain ⟨m, _, hmeq⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hord
  have hprim : IsPrimitiveRoot ζ (p ^ m) := hmeq ▸ IsPrimitiveRoot.orderOf ζ
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    rw [pow_zero] at hprim
    rw [IsPrimitiveRoot.one_right_iff.1 hprim, sub_self, norm_zero]
    exact one_pos
  · have h := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.normRootOfUnitySubOne_holds p m hpos ζ hprim
    have ht : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos m)
    have hlt : ‖ζ - 1‖ ^ Nat.totient (p ^ m) < 1 := by
      rw [h]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) ht.ne').1 hlt

theorem continuous_binomial_tsum_exponent (x : ℂ_[p]) (hx : ‖x‖ < 1) :
    Continuous fun c : ℤ_[p] => ∑' j : ℕ, (rankOneBaseCp p).ι (Ring.choose c j) * x ^ j := by
  refine continuous_tsum (u := fun j => ‖x‖ ^ j) (fun j => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hx) (fun j c => ?_)
  · have he : (fun c : ℤ_[p] => (rankOneBaseCp p).ι (Ring.choose c j) * x ^ j) =
        fun c => (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.binomialPolynomial ℂ_[p] j).eval ((rankOneBaseCp p).ι c) * x ^ j :=
      funext fun c => by rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.map_choose_eq_eval_binomialPolynomial]
    rw [he]
    exact ((Polynomial.continuous _).comp (rankOneBaseCp p).ι_cont).mul continuous_const
  · rw [norm_mul, norm_pow, norm_rankOneBaseCp_coe]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

theorem binomial_tsum_natCast (x : ℂ_[p]) (m : ℕ) :
    ∑' j : ℕ, (rankOneBaseCp p).ι (Ring.choose (m : ℤ_[p]) j) * x ^ j = (1 + x) ^ m := by
  rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun j hj => ?_)]
  · rw [add_comm (1 : ℂ_[p]) x, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Ring.choose_natCast, map_natCast, one_pow, mul_one, mul_comm]
  · rw [Finset.mem_range, not_lt] at hj
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, map_zero,
      zero_mul]

theorem binomial_tsum_rootOfUnity_eq_one (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) (c : ℤ_[p])
    (hc : (p : ℤ_[p]) ^ n ∣ c) :
    ∑' j : ℕ, (rankOneBaseCp p).ι (Ring.choose c j) * (ζ - 1) ^ j = 1 := by
  obtain ⟨t, rfl⟩ := hc
  have hx := norm_sub_one_lt_one_of_pow_prime_pow_eq_one₂ n ζ hζ
  have hG : (fun t : ℤ_[p] =>
      ∑' j : ℕ, (rankOneBaseCp p).ι (Ring.choose ((p : ℤ_[p]) ^ n * t) j) * (ζ - 1) ^ j) =
        fun _ => 1 := by
    refine PadicInt.denseRange_natCast.equalizer
      ((continuous_binomial_tsum_exponent (ζ - 1) hx).comp (continuous_const.mul continuous_id)) continuous_const ?_
    funext m
    simp only [Function.comp_apply]
    have hm : (p : ℤ_[p]) ^ n * (m : ℤ_[p]) = ((p ^ n * m : ℕ) : ℤ_[p]) := by push_cast; ring
    rw [hm, binomial_tsum_natCast, add_sub_cancel, pow_mul, hζ, one_pow]
  exact congrFun hG t

theorem kummerCocycleHypotheses_holds : kummerCocycleHypotheses := by
  intro p _ k hk
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [kummerCocycle, oneSubDivPow_one, padicBinomialSeries_zero]
  · intro a b ha hb
    have ha' : (p : ℤ_[p]) ^ k ∣ 1 - a := dvd_sub_comm.1 ha
    have hb' : (p : ℤ_[p]) ^ k ∣ 1 - b := dvd_sub_comm.1 hb
    ext i j
    fin_cases i
    fin_cases j
    simp only [kummerCocycle, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_one]
    rw [sub_bin, ← padicBinomialSeries_add, oneSubDivPow_mul k a b ha' hb', mul_comm a]
  · intro K
    refine ⟨K + k, fun a ha haN i j => ?_⟩
    have h1 : (p : ℤ_[p]) ^ k ∣ 1 - a := dvd_sub_comm.1 ha
    have h2 : (p : ℤ_[p]) ^ (k + K) ∣ (p : ℤ_[p]) ^ k * oneSubDivPow p k a := by
      rw [pow_mul_oneSubDivPow k a h1, add_comm]
      exact dvd_sub_comm.1 haN
    rw [pow_add] at h2
    have h3 := (mul_dvd_mul_iff_left (pow_ne_zero k padicInt_prime_ne_zero)).1 h2
    fin_cases i
    fin_cases j
    simp only [kummerCocycle]
    rw [Matrix.one_apply_eq]
    exact binomialSeries_sub_one_mem_padicSeriesMaxIdeal_pow K _ h3
  · intro n ζ hζ
    refine ⟨n + k, by omega, by omega, fun a ha => ?_⟩
    have h1 : (p : ℤ_[p]) ^ k ∣ 1 - a :=
      dvd_sub_comm.1 (dvd_trans (pow_dvd_pow _ (by omega)) ha)
    have h2 : (p : ℤ_[p]) ^ (k + n) ∣ (p : ℤ_[p]) ^ k * oneSubDivPow p k a := by
      rw [pow_mul_oneSubDivPow k a h1, add_comm]
      exact dvd_sub_comm.1 ha
    rw [pow_add] at h2
    have h3 := (mul_dvd_mul_iff_left (pow_ne_zero k padicInt_prime_ne_zero)).1 h2
    have hV : cocycleFibre p (kummerCocycle p k) ζ a = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp only [cocycleFibre, Matrix.map_apply, kummerCocycle, Matrix.one_apply_eq]
      unfold padicSeriesEval
      simp only [coeff_single_padicBinomialSeries, RingHom.id_apply]
      exact binomial_tsum_rootOfUnity_eq_one n ζ hζ _ h3
    refine ⟨by rw [hV, sub_self, zero_mul], ?_⟩
    have hWd : cocycleFirstJetAction p (kummerCocycle p k) ζ a =
        Matrix.fromBlocks 1 0 (cocycleDerivFibre p (kummerCocycle p k) ζ a) ((rankOneBaseCp p).ι a • 1) := by
      unfold cocycleFirstJetAction
      rw [hV]
    have key : (cocycleFirstJetAction p (kummerCocycle p k) ζ a - 1) *
        (cocycleFirstJetAction p (kummerCocycle p k) ζ a - (rankOneBaseCp p).ι a • 1) = 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [hWd, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
          Fin.fin_one_eq_zero] <;> ring
    rw [key, zero_mul]

end

end AbsoluteGrothendieck.SenOperatorRankOne.Inst
