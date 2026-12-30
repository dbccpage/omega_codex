import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section

section Gen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem norm_pow_sub_pow_mul_le {ρ : ℝ} {a b : K} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (k : ℕ) :
    ‖a ^ k - b ^ k‖ * ρ ≤ ‖a - b‖ * ρ ^ k := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans ha
  rcases k with _ | k
  · simp
  have e := (Commute.all a b).geom_sum₂_mul (k + 1)
  rw [← e, norm_mul, mul_comm (‖_‖) (‖a - b‖), mul_assoc, pow_succ]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ hρ
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ _) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖a‖ ^ i * ‖b‖ ^ (k + 1 - 1 - i) ≤ ρ ^ i * ρ ^ (k + 1 - 1 - i) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) (pow_le_pow_left₀ (norm_nonneg _) hb _)
          (by positivity) (by positivity)
    _ = ρ ^ k := by rw [← pow_add]; congr 1; omega

theorem evalOneVarUltrametric_lip {ρ : ℝ} {a b : K} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) {f : MvPowerSeries (Fin 1) K}
    (hf : f ∈ tateAlgebraEqualRadius K 1 ρ) :
    ‖evalOneVarUltrametric a f - evalOneVarUltrametric b f‖ * ρ ≤ ‖a - b‖ * polyradiusGaussNorm (fun _ : Fin 1 => ρ) f := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans ha
  have sa := summable_coeff_single_mul_pow ha hf
  have sb := summable_coeff_single_mul_pow hb hf
  unfold evalOneVarUltrametric
  rw [← sa.tsum_sub sb]
  have hs := (sa.sub sb).hasSum.tendsto_sum_nat
  have hg0 : 0 ≤ ‖a - b‖ * polyradiusGaussNorm (fun _ : Fin 1 => ρ) f :=
    mul_nonneg (norm_nonneg _) (MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a)
  have key : ∀ N, ‖∑ k ∈ Finset.range N, (coeff (Finsupp.single 0 k) f * a ^ k -
      coeff (Finsupp.single 0 k) f * b ^ k)‖ * ρ ≤ ‖a - b‖ * polyradiusGaussNorm (fun _ : Fin 1 => ρ) f := by
    intro N
    by_cases hρ0 : ρ = 0
    · calc _ = (0 : ℝ) := by rw [hρ0, mul_zero]
        _ ≤ _ := hg0
    have hρp : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    rw [← le_div_iff₀ hρp]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hg0 hρ) fun k _ => ?_
    rw [le_div_iff₀ hρp, ← mul_sub, norm_mul, mul_assoc]
    have hc := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hf (Finsupp.single 0 k)
    simp only [Finsupp.prod_single_index, pow_zero] at hc
    calc ‖coeff (Finsupp.single 0 k) f‖ * (‖a ^ k - b ^ k‖ * ρ)
        ≤ ‖coeff (Finsupp.single 0 k) f‖ * (‖a - b‖ * ρ ^ k) :=
          mul_le_mul_of_nonneg_left (norm_pow_sub_pow_mul_le ha hb k) (norm_nonneg _)
      _ = ‖a - b‖ * (‖coeff (Finsupp.single 0 k) f‖ * ρ ^ k) := by ring
      _ ≤ ‖a - b‖ * polyradiusGaussNorm (fun _ : Fin 1 => ρ) f := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  have ht := (hs.norm.mul_const ρ)
  exact le_of_tendsto ht (Eventually.of_forall key)

end Gen

section Cp

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_one_add_pow_prime_sub_one_le_max {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) :
    ‖(1 + z) ^ p - 1‖ ≤ max (‖z‖ ^ p) ((p : ℝ)⁻¹ * ‖z‖) := by
  have hp1 : 1 < p := hp.out.one_lt
  have e : (1 + z) ^ p - 1 = z ^ p + ∑ i ∈ Finset.Ioo 0 p, (p.choose i : ℂ_[p]) * z ^ i := by
    rw [add_comm, add_pow]
    have hs : Finset.range (p + 1) = insert p (insert 0 (Finset.Ioo 0 p)) := by
      ext i; simp [Finset.mem_Ioo, Finset.mem_range]; omega
    rw [hs, Finset.sum_insert (by simp [hp.out.ne_zero]), Finset.sum_insert (by simp [Finset.mem_Ioo])]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right, one_mul]
    have : ∑ x ∈ Finset.Ioo 0 p, z ^ x * (p.choose x : ℂ_[p]) =
        ∑ i ∈ Finset.Ioo 0 p, (p.choose i : ℂ_[p]) * z ^ i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (le_of_eq (norm_pow _ _)) ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [Finset.mem_Ioo] at hi
  obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (Nat.pos_iff_ne_zero.mp hi.1) hi.2
  rw [hq, Nat.cast_mul, norm_mul, norm_mul, norm_pow]
  have hpn : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := (rankOneBaseCp p).norm_p
  have hq1 : ‖(q : ℂ_[p])‖ ≤ 1 := by
    have := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one (p := p) (q : ℤ_[p]); rwa [map_natCast] at this
  rw [hpn]
  have h1 : ‖z‖ ^ i ≤ ‖z‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg z) hz hi.1
  calc (p : ℝ)⁻¹ * ‖(q : ℂ_[p])‖ * ‖z‖ ^ i ≤ (p : ℝ)⁻¹ * 1 * ‖z‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq1 (by positivity)) h1 (by positivity) (by positivity)
    _ = (p : ℝ)⁻¹ * ‖z‖ := by ring

theorem norm_one_add_pow_prime_pow_sub_one_le {ρ : ℝ} (hρ1 : ρ ≤ 1) {z : ℂ_[p]} (hz : ‖z‖ ≤ ρ) (k : ℕ) :
    ‖(1 + z) ^ (p ^ k) - 1‖ ≤ ‖z‖ * max (ρ ^ (p - 1)) (p : ℝ)⁻¹ ^ k := by
  have hp1 : 1 < p := hp.out.one_lt
  set lam := max (ρ ^ (p - 1)) (p : ℝ)⁻¹ with hlam
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  have hl0 : 0 ≤ lam := le_max_of_le_right (by positivity)
  have hl1 : lam ≤ 1 := max_le (pow_le_one₀ hρ0 hρ1) (inv_le_one_of_one_le₀ (by exact_mod_cast hp1.le))
  induction k with
  | zero => simp
  | succ k ih =>
    set zk := (1 + z) ^ (p ^ k) - 1 with hzk
    have hk1 : ‖zk‖ ≤ ‖z‖ := ih.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hl0 hl1))
    have e : (1 + z) ^ (p ^ (k + 1)) - 1 = (1 + zk) ^ p - 1 := by
      rw [hzk, add_sub_cancel, pow_succ, pow_mul]
    rw [e]
    refine (norm_one_add_pow_prime_sub_one_le_max (hk1.trans (hz.trans hρ1))).trans (max_le ?_ ?_)
    · have : ‖zk‖ ^ p = ‖zk‖ * ‖zk‖ ^ (p - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]
      calc ‖zk‖ * ‖zk‖ ^ (p - 1) ≤ (‖z‖ * lam ^ k) * lam :=
            mul_le_mul ih ((pow_le_pow_left₀ (norm_nonneg _) (hk1.trans hz) _).trans (le_max_left _ _))
              (by positivity) (by positivity)
        _ = ‖z‖ * lam ^ (k + 1) := by ring
    · calc (p : ℝ)⁻¹ * ‖zk‖ ≤ lam * (‖z‖ * lam ^ k) :=
            mul_le_mul (le_max_right _ _) ih (norm_nonneg _) hl0
        _ = ‖z‖ * lam ^ (k + 1) := by ring

theorem norm_binomial_sub_one_sub_self_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x : ℂ_[p]} (hx : ‖x‖ ≤ ρ) {ν : ℕ} {a : ℤ_[p]}
    (ha : isOneModPow p ν a) :
    ‖seriesEvalCp x (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1) - x‖ ≤ ρ * max (ρ ^ (p - 1)) (p : ℝ)⁻¹ ^ ν := by
  obtain ⟨b, hb⟩ := ha
  have hιle := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one (p := p)
  have ha' : a = 1 + b * (p : ℤ_[p]) ^ ν := by linear_combination hb
  have hpn : ((p : ℤ_[p]) ^ ν) = ((p ^ ν : ℕ) : ℤ_[p]) := by push_cast; ring
  have hcomp := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.subst_padicBinomialSeries (rankOneBaseCp p).ι b ((p : ℤ_[p]) ^ ν)
  have hmem1 : (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 ρ :=
    add_mem (one_mem _) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two.X_mem_tateAlgebraEqualRadius₄ ρ)
  have hmemb : ∀ c : ℤ_[p], padicBinomialSeries₂ (rankOneBaseCp p).ι c ∈ tateAlgebraEqualRadius ℂ_[p] 1 ρ := fun c =>
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two.binomialSeries_mem_tateAlgebra _ hιle c ρ hρ0 hρ1
  set w := seriesEvalCp x (padicBinomialSeries₂ (rankOneBaseCp p).ι ((p : ℤ_[p]) ^ ν) - 1) with hw
  have hwv : w = (1 + x) ^ (p ^ ν) - 1 := by
    rw [hw, AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_sub hx (hmemb _) (one_mem _), AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_one, hpn, padicBinomialSeries_natCast,
      AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_pow hx hmem1, AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_add hx (one_mem _) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two.X_mem_tateAlgebraEqualRadius₄ ρ),
      AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_one, AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_X]
  have hwn : ‖w‖ ≤ ρ * max (ρ ^ (p - 1)) (p : ℝ)⁻¹ ^ ν := by
    rw [hwv]
    exact (norm_one_add_pow_prime_pow_sub_one_le hρ1.le hx ν).trans (mul_le_mul_of_nonneg_right hx (by positivity))
  have hl1 : max (ρ ^ (p - 1)) (p : ℝ)⁻¹ ≤ 1 :=
    max_le (pow_le_one₀ hρ0 hρ1.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))
  have hwρ : ‖w‖ ≤ ρ := hwn.trans (mul_le_of_le_one_right hρ0 (pow_le_one₀ (by positivity) hl1))
  have hev : seriesEvalCp x (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1) - x =
      (1 + x) * seriesEvalCp w (padicBinomialSeries₂ (rankOneBaseCp p).ι b - 1) := by
    rw [AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_sub hx (hmemb _) (one_mem _), ha', padicBinomialSeries_add, binomialSeries_one_eq_one_add_X,
      AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_mul hx hmem1 (hmemb _), ← hcomp,
      AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_subst hρ0 hρ1 _ (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.constantCoeff_binomial_sub_one _) (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_coeff_binomial_sub_one_le _) hx (hmemb b),
      ← hw, AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_sub hwρ (hmemb _) (one_mem _), AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_one,
      AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_add hx (one_mem _) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two.X_mem_tateAlgebraEqualRadius₄ ρ), AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_one,
      AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_X]
    simp only [AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_one]
    ring
  rw [hev, norm_mul]
  have h1x : ‖1 + x‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (le_of_eq norm_one) (hx.trans hρ1.le))
  have hg := AbsoluteGrothendieck.SenDataFromTilt.J.ev_g_le hρ0 hρ1 _ (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.constantCoeff_binomial_sub_one b) (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_coeff_binomial_sub_one_le b) hwρ
  calc ‖1 + x‖ * ‖seriesEvalCp w (padicBinomialSeries₂ (rankOneBaseCp p).ι b - 1)‖ ≤ 1 * ‖w‖ :=
        mul_le_mul h1x hg (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact hwn

end Cp

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
