import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.OperatorContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Powers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.RadiusBound

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem gauss_bin_small (b : ℤ_[p]) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : ‖b‖ ≤ r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ (rankOneBaseCp p).ι b - 1) ≤ r ^ 2 := by
  refine discGaussNorm_le_of_forall_coeff r (r ^ 2) (by positivity) _ fun n => ?_
  rw [bin_sub_c]
  split_ifs with hn
  · simp only [norm_zero, zero_mul]; positivity
  · rw [oneVarMvSeriesCoeff, coeff_padicBinomialSeries, Finsupp.single_eq_same]
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      subst h1
      rw [Ring.choose_one_right, iota_norm, pow_one, sq]
      exact mul_le_mul_of_nonneg_right hb hr0
    · calc ‖(rankOneBaseCp p).ι (Ring.choose b n)‖ * r ^ n ≤ 1 * r ^ n :=
            mul_le_mul_of_nonneg_right (norm_rankOneBaseCp_coe_le_one _) (by positivity)
        _ = r ^ n := one_mul _
        _ ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1.le h

theorem inv_prime_le_levelRadius (n : ℕ) : (p : ℝ)⁻¹ ≤ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine le_trans ?_ (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius_bounds (Fact.out : p.Prime) n).1
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)

theorem contractingElementExists_holds : contractingElementExists := by
  intro p _ hp3 R m0 U hG
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N2, hN2⟩ := hG.2.2.2.1 2
  set K := max (max m0 2) N2 with hK
  set a0 : ℤ_[p] := 1 + (p : ℤ_[p]) ^ K with ha0
  have hpne : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hsub : a0 - 1 = (p : ℤ_[p]) ^ K := by rw [ha0]; ring
  have descentField2 : ∀ m, m ≤ K → isOneModPow p m a0 := fun m hm => by
    unfold isOneModPow; rw [hsub]; exact pow_dvd_pow _ hm
  have hG0 : isOneModPow p m0 a0 := descentField2 m0 (by omega)
  have hmm := hN2 a0 hG0 (descentField2 N2 (by omega))
  refine ⟨a0, ?_, hG0, descentField2 2 (by omega), hmm, fun n => ?_⟩
  · intro h
    have h' := hsub
    rw [h, sub_self] at h'
    exact pow_ne_zero K hpne h'.symm
  set r := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n with hr
  have hrb := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius_bounds (Fact.out : p.Prime) n
  have hr0 : (p : ℝ)⁻¹ ≤ r := inv_prime_le_levelRadius n
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr0
  have hnorm : ‖a0 - 1‖ ≤ r := by
    rw [hsub, norm_pow, PadicInt.norm_p]
    refine le_trans ?_ hr0
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) (by omega)
  have hA : hasOperatorNormLe p r r (cocycleOperator p U a0 - 1) := by
    have h := hasOperatorNormLe_op_sub U a0 r hrpos hrb.2 (r ^ 2) r (by positivity) hrpos.le
      (fun i j => ?_) ?_
    · refine hasOperatorNormLe_mono h (max_le ?_ le_rfl)
      rw [sq]; exact mul_le_of_le_one_left hrpos.le hrb.2.le
    · rw [cocycleMatrixCp_sub_one]
      refine (AbsoluteGrothendieck.SenOperatorRankOne.A.gaussNorm_le_max_pow_of_mem_maxIdeal_pow p (hmm i j) hrpos.le hrb.2.le).trans (le_of_eq ?_)
      rw [max_eq_left hr0]
    · refine (gauss_binX a0 r hrpos.le hrb.2).trans ?_
      rw [← sq]
      exact gauss_bin_small (a0 - 1) r hrpos.le hrb.2 hnorm
  set A := cocycleOperator p U a0 - 1 with hAdef
  set N := p ^ (n + 3) with hN
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hpow : cocycleOperator p U (a0 ^ N) - 1 =
      ∑ k ∈ Finset.Ico 1 (N + 1), ((N.choose k : ℕ) : ℂ_[p]) • A ^ k := by
    rw [cocycleOperator_pow hG hG0 N hN1, show cocycleOperator p U a0 = A + 1 by rw [hAdef]; abel,
      (Commute.one_right A).add_pow, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, zero_add,
      add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ_[p]]
  rw [hpow]
  have hq : 0 ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
  refine hasOperatorNormLe_sum hrpos.le hq _ _ fun k hk => ?_
  obtain ⟨hk1, -⟩ := Finset.mem_Ico.mp hk
  refine hasOperatorNormLe_mono (hasOperatorNormLe_smul _ (hasOperatorNormLe_pow hrpos.le hA k)) ?_
  rw [natCast_iota]
  have hC := choose_norm_le (p := p) N k hk1
  have hNn : ‖((N : ℕ) : ℤ_[p])‖ = ((p : ℝ) ^ (n + 3))⁻¹ := by
    rw [hN, Nat.cast_pow, norm_pow, PadicInt.norm_p, inv_pow]
  rw [hNn] at hC
  have hkr := AbsoluteGrothendieck.SenOperatorRankOne.A.mul_levelRadius_pow_le_pow_succ p hp3 n k
  calc ‖((N.choose k : ℕ) : ℤ_[p])‖ * r ^ k ≤ (k * ((p : ℝ) ^ (n + 3))⁻¹) * r ^ k := by gcongr
    _ = ((p : ℝ) ^ (n + 3))⁻¹ * ((k : ℝ) * r ^ k) := by ring
    _ ≤ ((p : ℝ) ^ (n + 3))⁻¹ * (p : ℝ) ^ (n + 1) := by gcongr
    _ = ((p : ℝ) ^ 2)⁻¹ := by
        rw [show n + 3 = (n + 1) + 2 by ring, pow_add]
        field_simp

theorem exists_contracting_element : NearIdentityPowerExists := by
  intro p _ hp3 R m0 U hG
  obtain ⟨a0, h1, h2, h3, h4, h5⟩ := contractingElementExists_holds p hp3 R m0 U hG
  refine ⟨a0, h1, h2, h3, h4, 3, fun n v hv => ?_⟩
  have h := (h5 n v hv).2
  exact h

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
