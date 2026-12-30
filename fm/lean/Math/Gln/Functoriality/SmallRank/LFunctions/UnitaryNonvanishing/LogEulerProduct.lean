import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.LowerBoundNearOne
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.InertPlaces
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.EulerProductLogSums
theorem fib {α β : Type} (g : α → β) (m : ℕ) (hg : ∀ (b : β) (T : Finset α), (∀ a ∈ T, g a = b) → T.card ≤ m)
    {F : β → ℝ} (F0 : ∀ b, 0 ≤ F b) (hF : Summable F) :
    Summable (fun a => F (g a)) ∧ ∑' a, F (g a) ≤ m * ∑' b, F b := by
  have key : ∀ T : Finset α, ∑ a ∈ T, F (g a) ≤ m * ∑' b, F b := fun T => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := T.image g) (fun a ha => Finset.mem_image_of_mem _ ha)]
    calc ∑ b ∈ T.image g, ∑ a ∈ T with g a = b, F (g a)
        = ∑ b ∈ T.image g, ((T.filter fun a => g a = b).card : ℝ) * F b :=
          Finset.sum_congr rfl fun b _ => by
            rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ T.image g, (m : ℝ) * F b := Finset.sum_le_sum fun b _ => by
          have : ((T.filter fun a => g a = b).card : ℝ) ≤ m := by
            exact_mod_cast hg b _ fun a ha => (Finset.mem_filter.1 ha).2
          exact mul_le_mul_of_nonneg_right this (F0 b)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hF.sum_le_tsum _ fun b _ => F0 b) (Nat.cast_nonneg _)
  have s := summable_of_sum_le (fun a => F0 (g a)) key
  exact ⟨s, s.tsum_le_of_sum_le key⟩
variable {K : Type} [Field K] [NumberField K]
theorem q_pos (v : RankinSelbergTheory.Pl K) : 0 < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
theorem rp_pos (v : RankinSelbergTheory.Pl K) (s : ℝ) : 0 < SymplecticTransfer.qv v ^ s := Real.rpow_pos_of_pos (q_pos v) _
theorem cast_pch_pos (w : RankinSelbergTheory.Pl K) : (0 : ℝ) < UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ w := by exact_mod_cast (UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_prime₂ w).pos
theorem sum_q {s : ℝ} (hs : 1 < s) : Summable fun v : RankinSelbergTheory.Pl K => SymplecticTransfer.qv v ^ (-s) :=
  (UnitaryConverseTheorem.UnitaryConverseAssembly.summable_residueChar_rpow_neg hs).of_nonneg_of_le (fun v => (rp_pos v _).le) fun v =>
    Real.rpow_le_rpow_of_nonpos (cast_pch_pos v) (UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_le_qv v) (by linarith)
theorem term_bd {a x : ℂ} (h : ‖x‖ ≤ 1 / 2) (ha : ‖a‖ ≤ 1) :
    |Real.log ‖(1 - a * x)⁻¹‖ - (a * x).re| ≤ ‖x‖ ^ 2 := by
  set y := a * x
  have hy : ‖y‖ ≤ ‖x‖ := by
    simp only [y, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ha
  have hy2 : ‖y‖ ≤ 1 / 2 := hy.trans h
  have n1 : ‖-y‖ < 1 := by rw [norm_neg]; linarith
  have := Complex.norm_log_one_add_sub_self_le n1
  rw [norm_neg] at this
  have e : ‖y‖ ^ 2 * (1 - ‖y‖)⁻¹ / 2 ≤ ‖y‖ ^ 2 := by
    have : (1 - ‖y‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have p : 0 ≤ ‖y‖ ^ 2 := by positivity
    nlinarith
  have r := (Complex.abs_re_le_norm _).trans (this.trans e)
  rw [show (1 : ℂ) + -y = 1 - y by ring, Complex.sub_re, Complex.neg_re, Complex.log_re] at r
  rw [norm_inv, Real.log_inv]
  have : -Real.log ‖1 - y‖ - y.re = -(Real.log ‖1 - y‖ - -y.re) := by ring
  rw [this, abs_neg]
  refine r.trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2
theorem cq (v : RankinSelbergTheory.Pl K) (s : ℝ) : (SymplecticTransfer.qv v : ℂ) ^ (-(s : ℂ)) = ((SymplecticTransfer.qv v ^ (-s) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (q_pos v).le]; push_cast; rfl
theorem abs_tsum_re_sub_log_norm_eulerProduct_le (S : Finset (RankinSelbergTheory.Pl K)) (a : RankinSelbergTheory.Pl K → ℂ) (ha : ∀ v, ‖a v‖ ≤ 1) : ∃ C : ℝ, ∀ s : ℝ, 1 < s → ∀ L : ℂ,
    HasProd (fun v : {v // v ∉ S} => (1 - a v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ)))⁻¹) L →
    |∑' v, (a v).re * SymplecticTransfer.qv v ^ (-s) - Real.log ‖L‖| ≤ C := by
  have s2 : Summable fun v : RankinSelbergTheory.Pl K => SymplecticTransfer.qv v ^ (-(2 : ℝ)) := sum_q one_lt_two
  refine ⟨S.card + ∑' v : RankinSelbergTheory.Pl K, SymplecticTransfer.qv v ^ (-(2 : ℝ)), fun s h L hL => ?_⟩
  set x : RankinSelbergTheory.Pl K → ℝ := fun v => SymplecticTransfer.qv v ^ (-s) with hx
  have x0 : ∀ v, 0 < x v := fun v => rp_pos v _
  have x1 : ∀ v, x v ≤ 1 / 2 := fun v => RankinSelbergTheory.x_le (SymplecticTransfer.two_le_residueCard₃ v) h
  have x2 : ∀ v, x v ^ 2 ≤ SymplecticTransfer.qv v ^ (-(2 : ℝ)) := fun v => by
    simp only [hx]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (q_pos v).le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [SymplecticTransfer.two_le_residueCard₃ v]) (by push_cast; linarith)
  have sx : Summable x := sum_q h
  let b : RankinSelbergTheory.Pl K → ℝ := fun v => Real.log ‖(1 - a v * (x v : ℂ))⁻¹‖
  have re : ∀ v, (a v * (x v : ℂ)).re = (a v).re * x v := fun v => Complex.re_mul_ofReal _ _
  have nx : ∀ v, ‖(x v : ℂ)‖ = x v := fun v => by
    rw [Complex.norm_real, Real.norm_of_nonneg (x0 v).le]
  have tb : ∀ v, |b v - (a v).re * x v| ≤ x v ^ 2 := fun v => by
    have := term_bd (a := a v) (x := (x v : ℂ)) (by rw [nx]; exact x1 v) (ha v)
    rwa [re, nx] at this
  have rb : ∀ v, |(a v).re * x v| ≤ x v := fun v => by
    rw [abs_mul, abs_of_pos (x0 v)]
    exact mul_le_of_le_one_left (x0 v).le ((Complex.abs_re_le_norm _).trans (ha v))
  have sr : Summable fun v => (a v).re * x v := sx.of_norm_bounded rb
  have sb : Summable b := by
    have : Summable fun v => x v + SymplecticTransfer.qv v ^ (-(2 : ℝ)) := sx.add s2
    refine this.of_norm_bounded fun v => ?_
    have := abs_sub_abs_le_abs_sub (b v) ((a v).re * x v)
    rw [Real.norm_eq_abs]
    linarith [tb v, rb v, x2 v]
  have t1 : ∀ v, 1 - a v * (x v : ℂ) ≠ 0 := fun v => (RankinSelbergTheory.neg_log_norm_one_sub_bounds (a := a v * (x v : ℂ)) rfl (by
    rw [norm_mul, nx]
    exact (mul_le_of_le_one_left (x0 v).le (ha v)).trans (x1 v))).1
  have hB : HasProd (fun v : {v // v ∉ S} => Real.exp (b v.1)) (Real.exp (∑' v : {v // v ∉ S}, b v.1)) :=
    (sb.subtype _).hasSum.rexp
  have hN := hL.norm
  have e1 : (fun v : {v // v ∉ S} => Real.exp (b v.1)) =
      fun v : {v // v ∉ S} => ‖(1 - a v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ)))⁻¹‖ := funext fun v => by
    rw [cq]; exact Real.exp_log (norm_pos_iff.2 (inv_ne_zero (t1 v.1)))
  rw [e1] at hB
  have e2 := hB.unique hN
  rw [← e2, Real.log_exp, show ∑' v : {v // v ∉ S}, b v.1 = ∑' v, Set.indicator {v | v ∉ S} b v from
    tsum_subtype {v | v ∉ S} b, ← sr.tsum_sub (sb.indicator _)]
  have G : HasSum (fun v => (if v ∈ S then (1 : ℝ) else 0) + SymplecticTransfer.qv v ^ (-(2 : ℝ)))
      (S.card + ∑' v : RankinSelbergTheory.Pl K, SymplecticTransfer.qv v ^ (-(2 : ℝ))) := by
    have h1 : HasSum (fun v => if v ∈ S then (1 : ℝ) else 0) (S.card : ℝ) := by
      have h0 : HasSum (fun v => if v ∈ S then (1 : ℝ) else 0) (∑ v ∈ S, if v ∈ S then (1 : ℝ) else 0) :=
        hasSum_sum_of_ne_finset_zero fun v h => if_neg h
      have e0 : (∑ v ∈ S, if v ∈ S then (1 : ℝ) else 0) = S.card := by
        rw [Finset.sum_congr rfl fun v hv => if_pos hv]; simp
      rwa [e0] at h0
    exact h1.add s2.hasSum
  have := tsum_of_norm_bounded G (f := fun v => (a v).re * x v - Set.indicator {v | v ∉ S} b v) fun v => ?_
  · simpa using this
  by_cases m : v ∈ S
  · have : Set.indicator {v | v ∉ S} b v = 0 := Set.indicator_of_notMem (by simpa using m) _
    rw [this, if_pos m, sub_zero, Real.norm_eq_abs]
    have := rb v
    linarith [x1 v, rp_pos v (-(2 : ℝ))]
  · have : Set.indicator {v | v ∉ S} b v = b v := Set.indicator_of_mem (by simpa using m) _
    rw [this, if_neg m, zero_add, Real.norm_eq_abs, abs_sub_comm]
    exact (tb v).trans (x2 v)
end UnitaryConverseTheorem.EulerProductLogSums
