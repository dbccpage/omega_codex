import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace ArtinGaloisProofs.p82
noncomputable section
open Filter Topology
open scoped Nat
open ArtinSoluble.P (padicLogarithm)
open PadicHodge

variable {p : ℕ} [Fact p.Prime]

section gen
variable (p) {K : Type} [NormedField K] [na : NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
include p na

theorem norm_natCast_eq_padic_norm₂ (n : ℕ) : ‖(n : K)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) n, norm_algebraMap']

theorem inv_nat_le {n : ℕ} (hn : 0 < n) : ‖(n : K)‖⁻¹ ≤ n := by
  rw [norm_natCast_eq_padic_norm₂ p, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hn.ne'), Padic.valuation_natCast,
    zpow_neg, inv_inv, zpow_natCast, ← Nat.cast_pow, Nat.cast_le]
  exact Nat.le_of_dvd hn pow_padicValNat_dvd

theorem fact_tendsto : Tendsto (fun n : ℕ => ‖((n ! : ℕ) : K)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp := (Fact.out : p.Prime)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show ((p : ℝ)⁻¹) < 1 from
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  refine ⟨p ^ k, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (pow_pos hp.pos k) hn
  rw [dist_zero_right, norm_norm, norm_natCast_eq_padic_norm₂ p, hc, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (by
    simpa using Padic.norm_int_le_one (p := p) c)) hk

theorem binom {z : K} (hz : ‖z‖ ≤ 1 / 2) {m : ℕ} (hm : 0 < m) :
    ‖(1 + z) ^ m - 1 - m * z‖ ≤ ‖(m : K)‖ * (2 * ‖z‖ ^ 2) := by
  have e : (1 + z) ^ m - 1 - m * z = ∑ k ∈ Finset.Ico 2 (m + 1), z ^ k * (m.choose k : K) := by
    rw [add_comm (1 : K) z, add_pow]
    simp only [one_pow, mul_one]
    rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ m + 1 by omega)]
    simp [Finset.sum_range_succ]; ring
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
  obtain ⟨h2, -⟩ := Finset.mem_Ico.1 hk
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hc : ‖((i + 2 : ℕ) : K)‖ * ‖((m' + 1).choose (i + 2) : K)‖ ≤ ‖((m' + 1 : ℕ) : K)‖ := by
    rw [← norm_mul, ← Nat.cast_mul, mul_comm (i + 2), ← Nat.add_one_mul_choose_eq, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)
  have h0 : 0 < ‖((i + 2 : ℕ) : K)‖ := by
    rw [norm_natCast_eq_padic_norm₂ p]; exact norm_pos_iff.2 (Nat.cast_ne_zero.2 (by omega))
  have hc' : ‖((m' + 1).choose (i + 2) : K)‖ ≤ ‖((m' + 1 : ℕ) : K)‖ * ((i + 2 : ℕ) : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_nat_le p (K := K) (show 0 < i + 2 by omega)) (norm_nonneg _))
    rw [← div_eq_mul_inv, le_div_iff₀ h0, mul_comm]; exact hc
  rw [norm_mul, norm_pow]
  have hi : ((i + 2 : ℕ) : ℝ) * ‖z‖ ^ (i + 2) ≤ 2 * ‖z‖ ^ 2 := by
    have a : ((i + 2 : ℕ) : ℝ) ≤ 2 * 2 ^ i := by
      have : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
      exact_mod_cast (by omega : i + 2 ≤ 2 * 2 ^ i)
    calc ((i + 2 : ℕ) : ℝ) * ‖z‖ ^ (i + 2) ≤ (2 * 2 ^ i) * ((1 / 2) ^ i * ‖z‖ ^ 2) := by
          rw [pow_add]; gcongr
      _ = 2 * ‖z‖ ^ 2 := by
          rw [one_div, inv_pow]; field_simp
  calc ‖z‖ ^ (i + 2) * ‖((m' + 1).choose (i + 2) : K)‖
      ≤ ‖z‖ ^ (i + 2) * (‖((m' + 1 : ℕ) : K)‖ * ((i + 2 : ℕ) : ℝ)) := by gcongr
    _ = ‖((m' + 1 : ℕ) : K)‖ * (((i + 2 : ℕ) : ℝ) * ‖z‖ ^ (i + 2)) := by ring
    _ ≤ _ := by gcongr

def app (x : K) (n : ℕ) : K := (x ^ (n !) - 1) / ((n ! : ℕ) : K)

theorem fac_ne (n : ℕ) : ((n ! : ℕ) : K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_natCast_eq_padic_norm₂ p]
  exact norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 n.factorial_ne_zero)

theorem step {x : K} {n : ℕ} (h : ‖x ^ (n !) - 1‖ ≤ 1 / 2) :
    ‖app x (n + 1) - app x n‖ ≤ 2 * ‖app x n‖ * ‖x ^ (n !) - 1‖ := by
  have hm : ((n + 1 : ℕ) : K) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_natCast_eq_padic_norm₂ p]; exact norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 (by omega))
  have hf := fac_ne p (K := K) n
  have e : app x (n + 1) - app x n =
      ((1 + (x ^ (n !) - 1)) ^ (n + 1) - 1 - ((n + 1 : ℕ) : K) * (x ^ (n !) - 1)) / (((n + 1 : ℕ) : K) * ((n ! : ℕ) : K)) := by
    rw [app, app, Nat.factorial_succ, add_sub_cancel, ← pow_mul, mul_comm (n !)]
    push_cast at hm ⊢
    field_simp
    try ring
  rw [e, norm_div, norm_mul]
  refine (div_le_div_of_nonneg_right (binom p h (Nat.succ_pos n)) (by positivity)).trans_eq ?_
  rw [app, norm_div]
  have : ‖((n + 1 : ℕ) : K)‖ ≠ 0 := norm_ne_zero_iff.2 hm
  have : ‖((n ! : ℕ) : K)‖ ≠ 0 := norm_ne_zero_iff.2 hf
  field_simp

theorem stable {x : K} {N : ℕ} (h : ‖x ^ (N !) - 1‖ < 1 / 2) {n : ℕ} (hn : N ≤ n) :
    ‖app x n‖ = ‖app x N‖ ∧ ‖x ^ (n !) - 1‖ ≤ ‖x ^ (N !) - 1‖ ∧ ‖app x n - app x N‖ ≤ 2 * ‖app x N‖ * ‖x ^ (N !) - 1‖ := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨rfl, le_rfl, by simp [norm_nonneg, mul_nonneg]⟩
  | succ n hn ih =>
    obtain ⟨a, b, c⟩ := ih
    have s := step p (x := x) (n := n) (b.trans h.le)
    have s' : ‖app x (n + 1) - app x n‖ ≤ 2 * ‖app x N‖ * ‖x ^ (N !) - 1‖ := by
      refine s.trans ?_; rw [a]; gcongr
    have e : ‖app x (n + 1)‖ = ‖app x N‖ := by
      rcases eq_or_ne (app x N) 0 with z | z
      · rw [z, norm_zero] at s' a
        rw [norm_eq_zero.1 a] at s'
        simp only [sub_zero, mul_zero, zero_mul] at s'
        rw [z, norm_eq_zero.1 (le_antisymm s' (norm_nonneg _))]
      · have lt : ‖app x (n + 1) - app x n‖ < ‖app x n‖ := by
          rw [a]; refine s'.trans_lt ?_
          nlinarith [norm_pos_iff.2 z]
        have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne
        rw [sub_add_cancel, max_eq_right lt.le] at this
        rw [this, a]
    refine ⟨e, ?_, ?_⟩
    · have z : ∀ k, ‖x ^ (k !) - 1‖ = ‖((k ! : ℕ) : K)‖ * ‖app x k‖ := fun k => by
        rw [app, ← norm_mul, mul_div_cancel₀ _ (fac_ne p k)]
      refine le_trans ?_ b
      rw [z, z, e, a, Nat.factorial_succ, Nat.cast_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one K _)) (norm_nonneg _)
    · rw [← sub_add_sub_cancel _ (app x n)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le s' c)

theorem cauchy {x : K} {N : ℕ} (h : ‖x ^ (N !) - 1‖ < 1 / 2) : CauchySeq (app x) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have t : Tendsto (fun n => 2 * ‖app x N‖ * (‖((n ! : ℕ) : K)‖ * ‖app x N‖)) atTop (𝓝 0) := by
    simpa using ((fact_tendsto p (K := K)).mul_const ‖app x N‖).const_mul (2 * ‖app x N‖)
  obtain ⟨M, hM⟩ := ((t.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N)).exists
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨a, b, -⟩ := stable p h hM.2
  have c := (stable p (x := x) (N := M) (b.trans_lt h) hn).2.2
  rw [dist_eq_norm]
  refine c.trans_lt (lt_of_eq_of_lt ?_ hM.1)
  rw [a, show x ^ (M !) - 1 = ((M ! : ℕ) : K) * app x M by rw [app, mul_div_cancel₀ _ (fac_ne p M)],
    norm_mul, a]

def HasPadicLogarithm (x L : K) : Prop := (∃ N : ℕ, ‖x ^ (N !) - 1‖ < 1 / 2) ∧ Tendsto (app x) atTop (𝓝 L)

theorem HasPadicLogarithm.eq {x L : K} (h : HasPadicLogarithm x L) : padicLogarithm x = L :=
  h.2.limUnder_eq

theorem HasPadicLogarithm.norm_eq {x L : K} (h : HasPadicLogarithm x L) {N : ℕ} (hN : ‖x ^ (N !) - 1‖ < 1 / 2) :
    ‖L‖ = ‖app x N‖ ∧ ‖L - app x N‖ ≤ 2 * ‖app x N‖ * ‖x ^ (N !) - 1‖ :=
  ⟨tendsto_nhds_unique h.2.norm (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn =>
      (stable p hN hn).1.symm)),
    le_of_tendsto (h.2.sub_const (app x N)).norm ((eventually_ge_atTop N).mono fun _ hn => (stable p hN hn).2.2)⟩

theorem HasPadicLogarithm.mul {x y L M : K} (hx : HasPadicLogarithm x L) (hy : HasPadicLogarithm y M) : HasPadicLogarithm (x * y) (L + M) := by
  obtain ⟨⟨N, hN⟩, tx⟩ := hx
  obtain ⟨⟨N', hN'⟩, ty⟩ := hy
  refine ⟨⟨max N N', ?_⟩, ?_⟩
  · have a := (stable p hN (le_max_left N N')).2.1.trans_lt hN
    have b := (stable p hN' (le_max_right N N')).2.1.trans_lt hN'
    set k := Nat.factorial (max N N')
    set u := x ^ k - 1
    set v := y ^ k - 1
    rw [mul_pow, show x ^ k * y ^ k - 1 = u + v + u * v by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)) ?_)
    rw [norm_mul]
    nlinarith [norm_nonneg u, norm_nonneg v]
  · have t : Tendsto (fun n : ℕ => ((n ! : ℕ) : K)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (fact_tendsto p)
    have := (tx.add ty).add (t.mul (tx.mul ty))
    rw [zero_mul, add_zero] at this
    refine this.congr fun n => ?_
    simp only [app, mul_pow]
    field_simp [fac_ne p n]
    ring

theorem isPadicLog_one_zero : HasPadicLogarithm (1 : K) 0 := by
  refine ⟨⟨0, by simp⟩, ?_⟩
  have : app (1 : K) = fun _ => 0 := funext fun n => by simp [app]
  rw [this]; exact tendsto_const_nhds

theorem HasPadicLogarithm.zero {x : K} (h : HasPadicLogarithm x 0) : ∃ n, 0 < n ∧ x ^ n = 1 := by
  obtain ⟨N, hN⟩ := h.1
  refine ⟨N !, N.factorial_pos, sub_eq_zero.1 ?_⟩
  have := (h.norm_eq p hN).1.symm
  rw [norm_zero, norm_eq_zero, app, div_eq_zero_iff] at this
  exact this.resolve_right (fac_ne p N)

end gen

theorem norm_natCast_algClosure_eq_padic_norm (n : ℕ) : ‖(n : Qp p)‖ = ‖(n : ℚ_[p])‖ := norm_natCast_eq_padic_norm₂ p n

theorem unit_small {x : Qp p} (hx : ‖x‖ = 1) : ∃ N : ℕ, ‖x ^ (N !) - 1‖ < 1 / 2 := by
  let E := IntermediateField.adjoin ℚ_[p] ({x} : Set (Qp p))
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let S : Submodule ℚ_[p] (Qp p) := E.toSubmodule
  have : FiniteDimensional ℚ_[p] S := this
  have : ProperSpace S := FiniteDimensional.proper ℚ_[p] S
  let y : ℕ → S := fun n => ⟨x ^ n, pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] x) n⟩
  obtain ⟨a, -, k₁, hφ, ht⟩ := (isCompact_closedBall (0 : S) 1).tendsto_subseq (x := y) fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (show ‖x ^ n‖ ≤ 1 by rw [norm_pow, hx, one_pow])
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq (1 / 2) (by norm_num)
  have h := hM (M + 1) (by omega) M le_rfl
  rw [dist_eq_norm] at h
  have lt' : k₁ M < k₁ (M + 1) := hφ (Nat.lt_succ_self M)
  refine ⟨k₁ (M + 1) - k₁ M, ?_⟩
  set k := k₁ (M + 1) - k₁ M with hk
  have h1 : ‖x ^ k - 1‖ < 1 / 2 := by
    have : ‖x ^ k₁ (M + 1) - x ^ k₁ M‖ < 1 / 2 := h
    rwa [show k₁ (M + 1) = k₁ M + k by omega, pow_add, ← mul_sub_one, norm_mul, norm_pow, hx, one_pow,
      one_mul] at this
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (show 0 < k from Nat.sub_pos_of_lt lt') le_rfl
  rw [hc, pow_mul]
  exact (PeriodModule.IntegralUnitCharacter.nrm_pow (by rw [norm_pow, hx, one_pow]) c).trans_lt h1

theorem exists_isPadicLog_mem_intermediateField {x : Qp p} (hx : ‖x‖ = 1) {E : IntermediateField ℚ_[p] (Qp p)} [FiniteDimensional ℚ_[p] E] (hE : x ∈ E) :
    ∃ L ∈ E, HasPadicLogarithm x L := by
  obtain ⟨N, hN⟩ := unit_small hx
  obtain ⟨L, hL, t⟩ := cauchySeq_tendsto_of_isComplete
    (Submodule.complete_of_finiteDimensional E.toSubmodule)
    (u := app x) (fun n => (show app x n ∈ E from div_mem (sub_mem (pow_mem hE _) (one_mem E)) (natCast_mem E _))) (cauchy p hN)
  exact ⟨L, hL, ⟨N, hN⟩, t⟩

theorem lg {x : Qp p} (hx : ‖x‖ = 1) : HasPadicLogarithm x (padicLogarithm x) := by
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({x} : Set (Qp p))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  obtain ⟨L, -, h⟩ := exists_isPadicLog_mem_intermediateField hx (IntermediateField.mem_adjoin_simple_self ℚ_[p] x)
  rwa [h.eq p]

theorem padicLog_mem_intermediateField {x : Qp p} (hx : ‖x‖ = 1) {E : IntermediateField ℚ_[p] (Qp p)} [FiniteDimensional ℚ_[p] E] (hE : x ∈ E) : padicLogarithm x ∈ E := by
  obtain ⟨L, hL, h⟩ := exists_isPadicLog_mem_intermediateField hx hE
  rwa [h.eq p]

theorem padicLog_mul₄ {x y : Qp p} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : padicLogarithm (x * y) = padicLogarithm x + padicLogarithm y :=
  ((lg hx).mul p (lg hy)).eq p

theorem padicLog_one₅ : padicLogarithm (1 : Qp p) = 0 := (isPadicLog_one_zero p (K := Qp p)).eq p

theorem exists_pow_eq_one_of_plog_eq_zero {x : Qp p} (hx : ‖x‖ = 1) (h : padicLogarithm x = 0) : ∃ n, 0 < n ∧ x ^ n = 1 :=
  (h ▸ lg hx).zero p

theorem padicLog_pow₂ {x : Qp p} (hx : ‖x‖ = 1) (n : ℕ) : padicLogarithm (x ^ n) = n * padicLogarithm x := by
  induction n with
  | zero => simpa using padicLog_one₅
  | succ n ih => rw [pow_succ, padicLog_mul₄ (by rw [norm_pow, hx, one_pow]) hx, ih]; push_cast; ring

theorem norm_near {x : Qp p} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this

theorem norm_plog_eq_norm_sub_one {x : Qp p} (h : ‖x - 1‖ < 1 / 2) :
    ‖padicLogarithm x‖ = ‖x - 1‖ ∧ ‖padicLogarithm x - (x - 1)‖ ≤ 2 * ‖x - 1‖ ^ 2 := by
  have hx := norm_near (h.trans (by norm_num))
  have := (lg hx).norm_eq p (N := 1) (by simpa using h)
  simpa [app, pow_two, mul_assoc] using this

theorem padicLog_galois_apply (g : Γ p) {x : Qp p} (hx : ‖x‖ = 1) : padicLogarithm (g x) = g (padicLogarithm x) := by
  obtain ⟨⟨N, hN⟩, t⟩ := lg hx
  have iso : Isometry g := AddMonoidHomClass.isometry_of_norm g fun y => norm_gal g y
  refine Filter.Tendsto.limUnder_eq ((((iso.continuous.tendsto _).comp t)).congr fun n => ?_)
  simp [app, map_div₀]

end
end ArtinGaloisProofs.p82
