import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.Circle
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.CyclotomicKernelCohomology
namespace ArtinGaloisProofs.PadicLogarithmBounds
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nb (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  have := PadicInt.norm_le_one (n : ℤ_[p])
  rwa [PadicInt.norm_def, PadicInt.coe_natCast] at this

theorem norm_choose_mul_norm_succ_le (k j : ℕ) :
    ‖(k.choose (j + 1) : ℚ_[p])‖ * ‖((j + 1 : ℕ) : ℚ_[p])‖ ≤ ‖(k : ℚ_[p])‖ := by
  rcases k with _ | k
  · simp
  · have h := Nat.add_one_mul_choose_eq k j
    have h2 : ((k + 1 : ℕ) : ℚ_[p]) * (k.choose j : ℚ_[p]) =
        ((k + 1).choose (j + 1) : ℚ_[p]) * ((j + 1 : ℕ) : ℚ_[p]) := by exact_mod_cast h
    rw [← norm_mul, ← h2, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (nb _)

theorem three_pow_ge (j : ℕ) : j + 3 ≤ 3 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem inv_pow_le_norm_add_two (hp3 : 3 ≤ p) (j : ℕ) : ((p : ℝ)⁻¹) ^ j ≤ ‖((j + 2 : ℕ) : ℚ_[p])‖ := by
  obtain ⟨v, r, hr, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := j + 2) (by omega) p
    (Fact.out : p.Prime).one_lt.ne'
  have hvj : v ≤ j := by
    by_contra hv
    push Not at hv
    have h1 : p ^ v ≤ j + 2 := by
      rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at e))
    have h2 : 3 ^ (j + 1) ≤ p ^ v :=
      (Nat.pow_le_pow_left hp3 _).trans (Nat.pow_le_pow_right (by omega) hv)
    have h3 := three_pow_ge j
    omega
  rw [e]
  push_cast
  rw [norm_mul, norm_pow, Padic.norm_p]
  have hr1 : ‖(r : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hr)).symm
  rw [hr1, mul_one]
  have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  exact pow_le_pow_of_le_one this h1 hvj

theorem L1 (hp3 : 3 ≤ p) {t : ℚ_[p]} (ht : ‖t‖ ≤ (p : ℝ)⁻¹) (k : ℕ) :
    ‖(1 + t) ^ k - 1 - (k : ℚ_[p]) * t‖ ≤ ‖(k : ℚ_[p])‖ * ‖t‖ ^ 2 := by
  rcases k with _ | k
  · simp
  have key : (1 + t) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℚ_[p]) * t =
      ∑ i ∈ Finset.range k, t ^ (i + 2) * ((k + 1).choose (i + 2) : ℚ_[p]) := by
    rw [add_comm, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one,
      Nat.choose_one_right]
    push_cast
    ring
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul, norm_pow, pow_add, mul_comm (‖t‖ ^ i), mul_assoc]
  rw [mul_comm ‖((k + 1 : ℕ) : ℚ_[p])‖]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ‖t‖ ^ i ≤ ‖((i + 2 : ℕ) : ℚ_[p])‖ :=
    (pow_le_pow_left₀ (norm_nonneg _) ht i).trans (inv_pow_le_norm_add_two hp3 i)
  have h2 := norm_choose_mul_norm_succ_le (p := p) (k + 1) (i + 1)
  calc ‖t‖ ^ i * ‖((k + 1).choose (i + 2) : ℚ_[p])‖
      ≤ ‖((i + 2 : ℕ) : ℚ_[p])‖ * ‖((k + 1).choose (i + 2) : ℚ_[p])‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖ := by rw [mul_comm]; exact h2

theorem L2 (hp3 : 3 ≤ p) {t : ℚ_[p]} (ht : ‖t‖ ≤ (p : ℝ)⁻¹) (k : ℕ) :
    ‖(1 + t) ^ k - 1‖ ≤ ‖(k : ℚ_[p])‖ * ‖t‖ := by
  have h1 : ‖t‖ ≤ 1 := ht.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  have e : (1 + t) ^ k - 1 = ((1 + t) ^ k - 1 - (k : ℚ_[p]) * t) + (k : ℚ_[p]) * t := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (L1 hp3 ht k).trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) h1
  · rw [norm_mul]

theorem L3 (hp3 : 3 ≤ p) {t : ℚ_[p]} (ht : ‖t‖ ≤ (p : ℝ)⁻¹) (k l : ℕ) (hk : k ≠ 0) (hl : l ≠ 0) :
    ‖((1 + t) ^ (k * l) - 1) / ((k * l : ℕ) : ℚ_[p]) - ((1 + t) ^ k - 1) / (k : ℚ_[p])‖ ≤
      ‖(k : ℚ_[p])‖ * ‖t‖ ^ 2 := by
  set T := (1 + t) ^ k - 1 with hT
  have hT1 : ‖T‖ ≤ ‖(k : ℚ_[p])‖ * ‖t‖ := L2 hp3 ht k
  have hT2 : ‖T‖ ≤ (p : ℝ)⁻¹ := hT1.trans (by
    refine (mul_le_of_le_one_left (norm_nonneg _) (nb k)).trans ht)
  have hk' : (k : ℚ_[p]) ≠ 0 := by exact_mod_cast hk
  have hl' : (l : ℚ_[p]) ≠ 0 := by exact_mod_cast hl
  have hkn : 0 < ‖(k : ℚ_[p])‖ := norm_pos_iff.2 hk'
  have hln : 0 < ‖(l : ℚ_[p])‖ := norm_pos_iff.2 hl'
  have e : ((1 + t) ^ (k * l) - 1) / ((k * l : ℕ) : ℚ_[p]) - T / (k : ℚ_[p]) =
      ((1 + T) ^ l - 1 - (l : ℚ_[p]) * T) / ((k : ℚ_[p]) * (l : ℚ_[p])) := by
    rw [hT, pow_mul]; push_cast; field_simp; ring
  rw [e, norm_div, norm_mul, div_le_iff₀ (mul_pos hkn hln)]
  calc ‖(1 + T) ^ l - 1 - (l : ℚ_[p]) * T‖ ≤ ‖(l : ℚ_[p])‖ * ‖T‖ ^ 2 := L1 hp3 hT2 l
    _ ≤ ‖(l : ℚ_[p])‖ * (‖(k : ℚ_[p])‖ * ‖t‖) ^ 2 := by gcongr
    _ = ‖(k : ℚ_[p])‖ * ‖t‖ ^ 2 * (‖(k : ℚ_[p])‖ * ‖(l : ℚ_[p])‖) := by ring

theorem fermatZ (u : ℤ_[p]ˣ) : ‖((u : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1‖ ≤ (p : ℝ)⁻¹ := by
  set z : ℤ_[p] := (u : ℤ_[p]) ^ (p - 1) - 1
  have hz : PadicInt.toZMod z = 0 := by
    simp only [z, map_sub, map_pow, map_one]
    rw [ZMod.pow_card_sub_one_eq_one, sub_self]
    intro h0
    have := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom u).isUnit
    simp [h0] at this
  have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod]; exact hz
  have hlt : ‖z‖ < 1 := (PadicInt.mem_nonunits).1 hm
  obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd z).1 hlt
  have : ((u : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1 = (z : ℚ_[p]) := by simp [z]
  rw [this, ← PadicInt.norm_def, hw, norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one w)

theorem pow_dvd_fact (s : ℕ) : p ^ s ∣ (p * s).factorial := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  induction s with
  | zero => simp
  | succ s ih =>
    have e : p * (s + 1) = (p * s + p - 1) + 1 := by rw [mul_add, mul_one]; omega
    rw [e, Nat.factorial_succ, pow_succ, mul_comm (p ^ s)]
    refine mul_dvd_mul ⟨s + 1, by rw [← e]⟩ (ih.trans (Nat.factorial_dvd_factorial (by omega)))

theorem norm_fact_le (s n : ℕ) (h : p * s ≤ n) : ‖(n.factorial : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ s := by
  obtain ⟨r, hr⟩ := (pow_dvd_fact (p := p) s).trans (Nat.factorial_dvd_factorial h)
  rw [hr]; push_cast
  rw [norm_mul, norm_pow, Padic.norm_p]
  exact mul_le_of_le_one_right (by positivity) (nb r)

theorem tendsto_norm_fact : Tendsto (fun n : ℕ => ‖(n.factorial : ℚ_[p])‖) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_fact_le (n / p) n (Nat.mul_div_le n p)) ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (Nat.tendsto_div_const_atTop hp0)

theorem tendsto_sub_le {f : ℕ → ℚ_[p]} {N : ℕ}
    (h : ∀ n ≥ N, ‖f (n + 1) - f n‖ ≤ ‖(n.factorial : ℚ_[p])‖) : CauchySeq f := by
  refine NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (tendsto_norm_fact (p := p))
  filter_upwards [eventually_ge_atTop N] with n hn using h n hn

theorem norm_mul_plog_sub_le_sq (hp3 : 3 ≤ p) (u : ℤ_[p]ˣ) :
    Tendsto (fun n : ℕ => (((u : ℤ_[p]) : ℚ_[p]) ^ n.factorial - 1) / (n.factorial : ℚ_[p])) atTop
        (𝓝 (ArtinSoluble.P.padicLogarithm ((u : ℤ_[p]) : ℚ_[p]))) ∧
      ‖ArtinSoluble.P.padicLogarithm ((u : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ∧
      Tendsto (fun n : ℕ => ((u : ℤ_[p]) : ℚ_[p]) ^ n.factorial) atTop (𝓝 1) ∧
      ‖((p - 1 : ℕ) : ℚ_[p]) * ArtinSoluble.P.padicLogarithm ((u : ℤ_[p]) : ℚ_[p]) - (((u : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1)‖ ≤
        ‖((u : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1‖ ^ 2 := by
  set x : ℚ_[p] := ((u : ℤ_[p]) : ℚ_[p]) with hx
  set t : ℚ_[p] := x ^ (p - 1) - 1 with htdef
  have ht : ‖t‖ ≤ (p : ℝ)⁻¹ := fermatZ u
  have ht1 : ‖t‖ ≤ 1 := ht.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  have hw : x ^ (p - 1) = 1 + t := by rw [htdef]; ring
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  set q : ℕ → ℕ := fun n => n.factorial / (p - 1) with hqdef
  have hfq : ∀ n ≥ p - 1, n.factorial = (p - 1) * q n := fun n hn =>
    (Nat.mul_div_cancel' (Nat.dvd_factorial hp1 hn)).symm
  have hq0 : ∀ n ≥ p - 1, q n ≠ 0 := fun n hn h => by
    have := hfq n hn; rw [h, mul_zero] at this; exact Nat.factorial_ne_zero n this
  have hqs : ∀ n ≥ p - 1, q (n + 1) = q n * (n + 1) := fun n hn => by
    simp only [hqdef]
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial hp1 hn), mul_comm]
  have hxq : ∀ n ≥ p - 1, x ^ n.factorial = (1 + t) ^ (q n) := fun n hn => by
    rw [hfq n hn, pow_mul, hw]
  have hnq : ∀ n ≥ p - 1, ‖(n.factorial : ℚ_[p])‖ = ‖(q n : ℚ_[p])‖ := fun n hn => by
    rw [hfq n hn, Nat.cast_mul, norm_mul, Padic.norm_natCast_p_sub_one, one_mul]
  set b : ℕ → ℚ_[p] := fun n => ((1 + t) ^ (q n) - 1) / (q n : ℚ_[p]) with hbdef
  have hb : ∀ n ≥ p - 1, ‖b (n + 1) - b n‖ ≤ ‖(n.factorial : ℚ_[p])‖ := fun n hn => by
    simp only [hbdef]
    rw [hqs n hn]
    refine (L3 hp3 ht (q n) (n + 1) (hq0 n hn) (by omega)).trans ?_
    rw [hnq n hn]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht1)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (tendsto_sub_le hb)
  have ha : Tendsto (fun n : ℕ => (x ^ n.factorial - 1) / (n.factorial : ℚ_[p])) atTop
      (𝓝 (L / ((p - 1 : ℕ) : ℚ_[p]))) := by
    refine (hL.div_const _).congr' ?_
    filter_upwards [eventually_ge_atTop (p - 1)] with n hn
    simp only [hbdef]
    rw [hxq n hn, hfq n hn, Nat.cast_mul, div_div, mul_comm ((q n : ℕ) : ℚ_[p])]
  have hpl : ArtinSoluble.P.padicLogarithm x = L / ((p - 1 : ℕ) : ℚ_[p]) := by
    unfold ArtinSoluble.P.padicLogarithm; exact ha.limUnder_eq
  have hbound : ∀ n ≥ p - 1, ‖x ^ n.factorial - 1‖ ≤ ‖(n.factorial : ℚ_[p])‖ * ‖t‖ := fun n hn => by
    rw [hxq n hn, hnq n hn]; exact L2 hp3 ht _
  refine ⟨hpl ▸ ha, ?_, ?_, ?_⟩
  · rw [hpl]
    refine le_of_tendsto ha.norm ?_
    filter_upwards [eventually_ge_atTop (p - 1)] with n hn
    have hf0 : 0 < ‖(n.factorial : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast Nat.factorial_ne_zero n)
    rw [norm_div, div_le_iff₀ hf0]
    have h2 := mul_le_mul_of_nonneg_left ht (norm_nonneg ((n.factorial : ℚ_[p])))
    linarith [hbound n hn]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (tendsto_norm_fact (p := p))
    filter_upwards [eventually_ge_atTop (p - 1)] with n hn
    exact (hbound n hn).trans (mul_le_of_le_one_right (norm_nonneg _) ht1)
  · have hp1' : ((p - 1 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hp1.ne'
    rw [hpl, mul_div_cancel₀ _ hp1']
    refine le_of_tendsto (hL.sub_const t).norm ?_
    filter_upwards [eventually_ge_atTop (p - 1)] with n hn
    have hq' : (q n : ℚ_[p]) ≠ 0 := by exact_mod_cast hq0 n hn
    have hqn : 0 < ‖(q n : ℚ_[p])‖ := norm_pos_iff.2 hq'
    have e : b n - t = ((1 + t) ^ (q n) - 1 - (q n : ℚ_[p]) * t) / (q n : ℚ_[p]) := by
      simp only [hbdef]; field_simp
    rw [e, norm_div, div_le_iff₀ hqn]
    linarith [L1 hp3 ht (q n)]

theorem padicLog_units_mul (hp3 : 3 ≤ p) (u v : ℤ_[p]ˣ) :
    ArtinSoluble.P.padicLogarithm (((u * v : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
      ArtinSoluble.P.padicLogarithm ((u : ℤ_[p]) : ℚ_[p]) + ArtinSoluble.P.padicLogarithm ((v : ℤ_[p]) : ℚ_[p]) := by
  obtain ⟨hu, -, -, -⟩ := norm_mul_plog_sub_le_sq hp3 u
  obtain ⟨hv, -, hv1, -⟩ := norm_mul_plog_sub_le_sq hp3 v
  obtain ⟨huv, -, -, -⟩ := norm_mul_plog_sub_le_sq hp3 (u * v)
  refine tendsto_nhds_unique huv ?_
  have h := (hu.add hv).add (hu.mul (hv1.sub_const 1))
  rw [sub_self, mul_zero, add_zero] at h
  refine h.congr fun n => ?_
  rw [Units.val_mul, PadicInt.coe_mul, mul_pow]
  have : (n.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

theorem chi_mul' (a b : Γ p) :
    cyclotomicCharacter (Qp p) p (a * b).toRingEquiv =
      cyclotomicCharacter (Qp p) p a.toRingEquiv * cyclotomicCharacter (Qp p) p b.toRingEquiv := by
  rw [← map_mul]; rfl

theorem logEps_mul (hp3 : 3 ≤ p) (a b : Γ p) : logEps (a * b) = logEps a + logEps b := by
  unfold logEps
  rw [chi_mul', padicLog_units_mul hp3]

theorem norm_logEps (hp3 : 3 ≤ p) (g : Γ p) : ‖logEps g‖ ≤ (p : ℝ)⁻¹ := (norm_mul_plog_sub_le_sq hp3 _).2.1

theorem norm_logEps_le_one (hp3 : 3 ≤ p) (g : Γ p) : ‖logEps g‖ ≤ 1 :=
  (norm_logEps hp3 g).trans (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))

theorem coe_cyclotomicLog (hp3 : 3 ≤ p) (g : Γ p) : ((logCyclotomicInt₂ g : ℤ_[p]) : ℚ_[p]) = logEps g := by
  have h := norm_logEps_le_one hp3 g
  simp [logCyclotomicInt₂, h]

theorem cyclotomicLog_mul (hp3 : 3 ≤ p) (a b : Γ p) : logCyclotomicInt₂ (a * b) = logCyclotomicInt₂ a + logCyclotomicInt₂ b := by
  apply Subtype.ext
  change ((logCyclotomicInt₂ (a * b) : ℤ_[p]) : ℚ_[p]) = ((logCyclotomicInt₂ a : ℤ_[p]) : ℚ_[p]) + ((logCyclotomicInt₂ b : ℤ_[p]) : ℚ_[p])
  rw [coe_cyclotomicLog hp3, coe_cyclotomicLog hp3, coe_cyclotomicLog hp3, logEps_mul hp3]

end
end ArtinGaloisProofs.PadicLogarithmBounds
