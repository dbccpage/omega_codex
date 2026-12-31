import Mathlib
open Filter Topology Finset LSeries ArithmeticFunction
noncomputable section
namespace TotallyRealModularity.HasseBoundPowerSeries
abbrev ComplexArithmeticFunction : Type := ArithmeticFunction ℂ
variable {s : ℂ} {f g : ComplexArithmeticFunction} {c d : ℝ}
def Bd (s : ℂ) (f : ComplexArithmeticFunction) (c : ℝ) : Prop := ∀ A : Finset ℕ, ∑ n ∈ A, ‖term f s n‖ ≤ c

lemma Bd.nn (h : Bd s f c) : 0 ≤ c := by simpa using h ∅
lemma Bd.mono (h : Bd s f c) (hc : c ≤ d) : Bd s f d := fun A => (h A).trans hc
lemma Bd.sn (h : Bd s f c) : Summable fun n => ‖term f s n‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) h
lemma Bd.sm (h : Bd s f c) : LSeriesSummable f s := h.sn.of_norm
lemma Bd.norm_le (h : Bd s f c) : ‖LSeries f s‖ ≤ c :=
  (norm_tsum_le_tsum_norm h.sn).trans (h.sn.tsum_le_of_sum_le h)
lemma Bd.add (h : Bd s f c) (h' : Bd s g d) : Bd s (f + g) (c + d) := fun A => by
  refine le_trans (sum_le_sum fun n _ => ?_) ((sum_add_distrib).trans_le (add_le_add (h A) (h' A)))
  have : ((f + g : ComplexArithmeticFunction) : ℕ → ℂ) = (f : ℕ → ℂ) + g := rfl
  rw [this, term_add_apply]
  exact norm_add_le _ _
lemma Bd.mul (h : Bd s f c) (h' : Bd s g d) : Bd s (f * g) (c * d) := fun A => by
  classical
  have e : ∀ n, ‖term (f * g : ComplexArithmeticFunction) s n‖ ≤
      ∑ p ∈ n.divisorsAntidiagonal, ‖term f s p.1‖ * ‖term g s p.2‖ := fun n => by
    rw [← ArithmeticFunction.coe_mul, term_convolution]
    exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => (norm_mul _ _).le)
  refine (sum_le_sum fun n _ => e n).trans ?_
  rw [← sum_biUnion (fun m _ n _ hmn => disjoint_left.2 fun p hp hq =>
    hmn ((Nat.mem_divisorsAntidiagonal.1 hp).1.symm.trans (Nat.mem_divisorsAntidiagonal.1 hq).1))]
  refine (sum_le_sum_of_subset_of_nonneg subset_product fun _ _ _ => by positivity).trans ?_
  rw [sum_product' _ _ fun a b => ‖term f s a‖ * ‖term g s b‖, ← sum_mul_sum]
  exact mul_le_mul (h _) (h' _) (by positivity) h.nn
lemma of_hasSum (h : HasSum (fun n => ‖term f s n‖) c) : Bd s f c :=
  fun A => sum_le_hasSum A (fun _ _ => norm_nonneg _) h
lemma term_one' (n : ℕ) : term (1 : ComplexArithmeticFunction) s n = if n = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn, one_apply]; split_ifs with h <;> simp [h]
lemma bd_one : Bd s 1 1 := of_hasSum (by
  convert hasSum_ite_eq 1 (1 : ℝ) using 2
  rw [term_one']; split_ifs <;> simp)
lemma LSeries_one_eq_one : LSeries (1 : ComplexArithmeticFunction) s = 1 := by
  simp only [LSeries, term_one']; exact tsum_ite_eq 1 fun _ => (1 : ℂ)
lemma bd_zero : Bd s 0 0 := fun A => by
  have : ∀ n, term (0 : ComplexArithmeticFunction) s n = 0 := fun n => by simp [term]
  simp [this]
lemma Bd.of_sub (h : Bd s (f - 1) c) : Bd s f (c + 1) := by simpa using h.add bd_one
lemma Bd.mul_sub (h : Bd s (f - 1) c) (h' : Bd s (g - 1) d) : Bd s (f * g - 1) (c * d + c + d) := by
  convert ((h.mul h').add h).add h' using 1; ring

variable {ι : Type} {F : ι → ComplexArithmeticFunction} {u : ι → ℝ}
lemma bd_prod (h : ∀ i, Bd s (F i - 1) (u i)) (T : Finset ι) :
    Bd s (∏ i ∈ T, F i - 1) (Real.exp (∑ i ∈ T, u i) - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using bd_zero
  | insert i T hi ih =>
    rw [prod_insert hi, sum_insert hi, Real.exp_add]
    refine ((h i).mul_sub ih).mono ?_
    nlinarith [Real.add_one_le_exp (u i), Real.exp_pos (∑ i ∈ T, u i)]
lemma LSeries_finset_prod (h : ∀ i, Bd s (F i - 1) (u i)) (T : Finset ι) :
    LSeries (∏ i ∈ T, F i : ComplexArithmeticFunction) s = ∏ i ∈ T, LSeries (F i) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using LSeries_one_eq_one
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, ← ih]
    exact LSeries_mul' (h i).of_sub.sm (bd_prod h T).of_sub.sm

theorem hasProd_euler (h : ∀ i, Bd s (F i - 1) (u i)) (hu : Summable u) (E : ComplexArithmeticFunction)
    (hE : ∀ n, ∀ᶠ T in atTop, (∏ i ∈ T, F i) n = E n) :
    HasProd (fun i => LSeries (F i) s) (LSeries E s) := by
  classical
  have u0 : ∀ i, 0 ≤ u i := fun i => (h i).nn
  let t : Finset ι → ℝ := fun T => ∑' i : {i // i ∉ T}, u i
  let M := Real.exp (∑' i, u i)
  have hM : ∀ T : Finset ι, Bd s (∏ i ∈ T, F i) M := fun T => (bd_prod h T).of_sub.mono (by
    simpa [M] using hu.sum_le_tsum T fun i _ => u0 i)
  have key : ∀ T : Finset ι, Bd s (E - ∏ i ∈ T, F i) ((Real.exp (t T) - 1) * M) := fun T A => by
    obtain ⟨T', h1, h2⟩ := (((eventually_all_finset A).2 fun n _ => hE n).and
      (eventually_ge_atTop T)).exists
    have b := ((bd_prod h (T' \ T)).mul (hM T)) A
    rw [sub_mul, prod_sdiff h2, one_mul] at b
    refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) (b.trans ?_)
    · have e : ∀ f g : ComplexArithmeticFunction, (f - g) n = f n - g n := fun f g => by
        rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, sub_eq_add_neg]
      simp only [term, e, h1 n hn]
    · have : ∑ i ∈ T' \ T, u i ≤ t T := by
        rw [← sum_subtype_of_mem (p := fun i => i ∉ T) u fun i hi => (mem_sdiff.1 hi).2]
        exact (hu.subtype _).sum_le_tsum _ fun i _ => u0 i
      gcongr
  have lim : Tendsto (fun T => (Real.exp (t T) - 1) * M) atTop (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp (tendsto_tsum_compl_atTop_zero u)).sub_const 1
    simpa using this.mul_const M
  rw [HasProd, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) lim
  have e : LSeries E s = LSeries (E - ∏ i ∈ T, F i : ComplexArithmeticFunction) s + LSeries (∏ i ∈ T, F i : ComplexArithmeticFunction) s := by
    rw [← LSeries_add (key T).sm (hM T).sm]
    congr 1
    exact congrArg (fun x : ComplexArithmeticFunction => (x : ℕ → ℂ)) (sub_add_cancel E _).symm
  rw [← LSeries_finset_prod h, e, norm_sub_rev, add_sub_cancel_right]
  exact (key T).norm_le

lemma hs_ps {E : Type} [AddCommMonoid E] [TopologicalSpace E] (φ : ℂ → E) (h0 : φ 0 = 0) {q : ℕ} (hq : 1 < q)
    (p : PowerSeries ℂ) {e : E} (h : HasSum (fun k => φ (p.coeff k * ((q : ℂ) ^ (-s)) ^ k)) e) :
    HasSum (fun n => φ (term (ofPowerSeries q p) s n)) e := by
  rw [← (Nat.pow_right_injective hq).hasSum_iff]
  · convert h using 2 with k
    have : q ^ k ≠ 0 := by positivity
    simp only [Function.comp]
    rw [term_of_ne_zero this, ofPowerSeries_apply_pow hq, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      Complex.cpow_nat_mul,      Complex.cpow_neg, inv_pow, div_eq_mul_inv]
  · intro n hn
    have : ofPowerSeries q p n = 0 := by
      rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn, Pi.zero_apply]
    simp [term, this, h0]
def geo (α : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => α ^ k
lemma geo_mul (α : ℂ) : geo α * (1 - PowerSeries.C α * PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero => simp [geo]
  | succ n => simp [geo, mul_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, pow_succ]
variable {q : ℕ} {α : ℂ}
lemma LSeries_geometric_factor (hq : 1 < q) (h : ‖α * (q : ℂ) ^ (-s)‖ < 1) :
    LSeries (ofPowerSeries q (geo α)) s = (1 - α * (q : ℂ) ^ (-s))⁻¹ :=
  (hs_ps id rfl hq _ (by simpa [geo, mul_pow] using hasSum_geometric_of_norm_lt_one h)).tsum_eq
lemma bd_geo (hq : 1 < q) (h : ‖α * (q : ℂ) ^ (-s)‖ ≤ c) (hc : c ≤ 1 / 2) :
    Bd s (ofPowerSeries q (geo α) - 1) (2 * c) := by
  have h1 : ‖α * (q : ℂ) ^ (-s)‖ < 1 := by linarith
  have h0 := norm_nonneg (α * (q : ℂ) ^ (-s))
  rw [← map_one (ofPowerSeries q), ← map_sub]
  refine (of_hasSum (hs_ps norm norm_zero hq _ (e := (1 - ‖α * (q : ℂ) ^ (-s)‖)⁻¹ - 1) ?_)).mono ?_
  · refine ((hasSum_geometric_of_lt_one h0 h1).sub (hasSum_ite_eq 0 (1 : ℝ))).congr_fun fun k => ?_
    cases k <;> simp [geo, mul_pow, PowerSeries.coeff_one]
  · rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
end TotallyRealModularity.HasseBoundPowerSeries
