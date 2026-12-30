import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Logarithm.Lemmas

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def padicLogSeq (x : ℂ_[p]) (k : ℕ) : ℂ_[p] := ((p : ℂ_[p]) ^ k)⁻¹ * (x ^ (p ^ k) - 1)

theorem padicComplex_norm_add_eq_of_lt {a b : ℂ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem norm_one_add_pow_prime_sub_one (hp : p ≠ 2) (v : ℂ_[p]) (hv : ‖v‖ ≤ (p : ℝ)⁻¹) :
    ‖(1 + v) ^ p - 1‖ = ‖v‖ * (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  by_cases h0 : v = 0
  · subst h0; simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr h0
  have hv1 : ‖v‖ < 1 := hv.trans_lt hr1
  have e : (1 + v) ^ p - 1 = (p : ℂ_[p]) * v + ((1 + v) ^ p - 1 - (p : ℂ_[p]) * v) := by ring
  have hpv : ‖(p : ℂ_[p]) * v‖ = ‖v‖ * (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_prime_padicComplex₅, mul_comm]
  have hw := norm_one_add_pow_prime_sub_le hp v hv
  have hlt : ‖(1 + v) ^ p - 1 - (p : ℂ_[p]) * v‖ < ‖(p : ℂ_[p]) * v‖ := by
    rw [hpv]
    refine hw.trans_lt ?_
    have : ‖v‖ ^ 2 < ‖v‖ := by nlinarith
    exact mul_lt_mul_of_pos_right this hr0
  rw [e, padicComplex_norm_add_eq_of_lt hlt, hpv]

theorem norm_pow_prime_pow_sub_one₂ (hp : p ≠ 2) (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (k : ℕ) :
    ‖x ^ (p ^ k) - 1‖ = ‖x - 1‖ * (p : ℝ)⁻¹ ^ k := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (p ^ (k + 1)) = (1 + (x ^ (p ^ k) - 1)) ^ p := by
      rw [pow_succ, pow_mul]; ring
    have hv : ‖x ^ (p ^ k) - 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [ih]
      calc ‖x - 1‖ * (p : ℝ)⁻¹ ^ k ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul hx (pow_le_one₀ hr0 hr1) (by positivity) hr0
        _ = (p : ℝ)⁻¹ := mul_one _
    rw [e, norm_one_add_pow_prime_sub_one hp _ hv, ih, pow_succ, mul_assoc]

theorem padicComplex_norm_inv_prime_pow (k : ℕ) : ‖((p : ℂ_[p]) ^ k)⁻¹‖ = ((p : ℝ)⁻¹ ^ k)⁻¹ := by
  rw [norm_inv, norm_pow, norm_prime_padicComplex₅]

theorem norm_padicLogSeq (hp : p ≠ 2) (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (k : ℕ) :
    ‖padicLogSeq x k‖ = ‖x - 1‖ := by
  have hr : (p : ℝ)⁻¹ ^ k ≠ 0 := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [padicLogSeq, norm_mul, padicComplex_norm_inv_prime_pow, norm_pow_prime_pow_sub_one₂ hp x hx k, mul_comm, mul_assoc,
    mul_inv_cancel₀ hr, mul_one]

theorem dist_padicLogSeq_succ_le (hp : p ≠ 2) (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (k : ℕ) :
    dist (padicLogSeq x k) (padicLogSeq x (k + 1)) ≤ 1 * (p : ℝ)⁻¹ ^ k := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  have hpc : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set v := x ^ (p ^ k) - 1 with hvdef
  have hvn : ‖v‖ = ‖x - 1‖ * (p : ℝ)⁻¹ ^ k := norm_pow_prime_pow_sub_one₂ hp x hx k
  have hv : ‖v‖ ≤ (p : ℝ)⁻¹ := by
    rw [hvn]
    calc ‖x - 1‖ * (p : ℝ)⁻¹ ^ k ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul hx (pow_le_one₀ hr0.le hr1) (by positivity) hr0.le
      _ = (p : ℝ)⁻¹ := mul_one _
  have e1 : x ^ (p ^ (k + 1)) = (1 + v) ^ p := by
    rw [hvdef, pow_succ, pow_mul]; ring
  have e : padicLogSeq x (k + 1) - padicLogSeq x k =
      ((p : ℂ_[p]) ^ (k + 1))⁻¹ * ((1 + v) ^ p - 1 - (p : ℂ_[p]) * v) := by
    rw [padicLogSeq, padicLogSeq, e1, ← hvdef]
    field_simp
    ring
  rw [dist_eq_norm, norm_sub_rev, e, norm_mul, padicComplex_norm_inv_prime_pow]
  have hw := norm_one_add_pow_prime_sub_le hp v hv
  have hT : ‖x - 1‖ ≤ 1 := hx.trans hr1
  have hT0 : 0 ≤ ‖x - 1‖ := norm_nonneg _
  have hrk : (0 : ℝ) < (p : ℝ)⁻¹ ^ (k + 1) := by positivity
  calc ((p : ℝ)⁻¹ ^ (k + 1))⁻¹ * ‖(1 + v) ^ p - 1 - (p : ℂ_[p]) * v‖
      ≤ ((p : ℝ)⁻¹ ^ (k + 1))⁻¹ * (‖v‖ ^ 2 * (p : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = ‖x - 1‖ ^ 2 * (p : ℝ)⁻¹ ^ k := by
        have key : ∀ r T : ℝ, r ≠ 0 → (r ^ (k + 1))⁻¹ * ((T * r ^ k) ^ 2 * r) = T ^ 2 * r ^ k := by
          intro r T hr; field_simp; ring
        rw [hvn]; exact key _ _ hr0.ne'
    _ ≤ 1 * (p : ℝ)⁻¹ ^ k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith

theorem tendsto_padicLogSeq (hp : p ≠ 2) (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    Tendsto (fun k : ℕ => padicLogSeq x k) atTop (𝓝 (padicLogLimit p x)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hc : CauchySeq (fun k : ℕ => padicLogSeq x k) :=
    cauchySeq_of_le_geometric ((p : ℝ)⁻¹) 1 hr1 (dist_padicLogSeq_succ_le hp x hx)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨L, hL⟩

theorem norm_padicLogLimit_eq (hp : p ≠ 2) (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖padicLogLimit p x‖ = ‖x - 1‖ := by
  have h := (tendsto_padicLogSeq hp x hx).norm
  have hc : (fun k : ℕ => ‖padicLogSeq x k‖) = fun _ => ‖x - 1‖ :=
    funext (norm_padicLogSeq hp x hx)
  rw [hc] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem padicLogLimit_mul (hp : p ≠ 2) (x y : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹)
    (hy : ‖y - 1‖ ≤ (p : ℝ)⁻¹) :
    padicLogLimit p (x * y) = padicLogLimit p x + padicLogLimit p y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hS : ‖y - 1‖ ≤ 1 := hy.trans hr1.le
  have hy0 : Tendsto (fun k : ℕ => y ^ (p ^ k) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    rw [norm_pow_prime_pow_sub_one₂ hp y hy k]
    exact mul_le_of_le_one_left (by positivity) hS
  have hsum : Tendsto (fun k : ℕ => padicLogSeq x k + padicLogSeq y k +
      padicLogSeq x k * (y ^ (p ^ k) - 1)) atTop
      (𝓝 (padicLogLimit p x + padicLogLimit p y + padicLogLimit p x * 0)) :=
    ((tendsto_padicLogSeq hp x hx).add (tendsto_padicLogSeq hp y hy)).add
      ((tendsto_padicLogSeq hp x hx).mul hy0)
  have hfun : (fun k : ℕ => padicLogSeq x k + padicLogSeq y k +
      padicLogSeq x k * (y ^ (p ^ k) - 1)) =
      fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * ((x * y) ^ (p ^ k) - 1) := by
    funext k
    rw [padicLogSeq, padicLogSeq, mul_pow]
    ring
  rw [hfun, mul_zero, add_zero] at hsum
  exact hsum.limUnder_eq

variable (p) in
theorem padicLogDiscProperties_holds : padicLogDiscProperties p := by
  intro hp
  exact ⟨fun x hx => tendsto_padicLogSeq hp x hx, fun x hx => norm_padicLogLimit_eq hp x hx,
    fun x y hx hy => padicLogLimit_mul hp x y hx hy⟩

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
