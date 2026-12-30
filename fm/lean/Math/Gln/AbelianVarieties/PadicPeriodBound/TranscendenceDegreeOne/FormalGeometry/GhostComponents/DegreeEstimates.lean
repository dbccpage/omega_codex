import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ArithmeticLemmas

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open PeriodBoundConeSystems Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms (slotwiseTensorAction)
open MvPowerSeries (coeff)
variable {p n : ℕ} [Fact p.Prime] {x : Fin n → ℂ_[p]} {F : PS n ℂ_[p]} {ρ B ε : ℝ}
theorem one_lt_cast_prime_real₂ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem norm_prime_padicComplex₂₁ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
theorem exists_norm_pow_eq_inv_prime (p : ℕ) [Fact p.Prime] {L : ℕ} (h : L ≠ 0) : ∃ w : ℂ_[p], w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖w‖ ^ L = (p : ℝ)⁻¹ := by
  obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (Nat.pos_of_ne_zero h)
  have a : ‖w‖ ^ L = (p : ℝ)⁻¹ := by rw [← norm_pow, e, norm_prime_padicComplex₂₁]
  have b := one_lt_cast_prime_real₂ (p := p)
  refine ⟨w, fun z => ?_, lt_of_not_ge fun l => ?_, a⟩
  · rw [z, norm_zero, zero_pow h] at a; exact (inv_pos.2 (by linarith)).ne a
  · exact (inv_lt_one_of_one_lt₀ b).not_ge (a ▸ one_le_pow₀ l)
theorem gg_add {a b : ℂ_[p]} (h : ‖a‖ ≤ ε) (k : ‖b‖ ≤ ε) : ‖a + b‖ ≤ ε := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem padicComplex_norm_sub_le {a b : ℂ_[p]} (h : ‖a‖ ≤ ε) (k : ‖b‖ ≤ ε) : ‖a - b‖ ≤ ε := by rw [sub_eq_add_neg]; exact gg_add h (by rwa [norm_neg])
theorem norm_seriesSum_le_of_coeff_bound (B0 : 0 ≤ B) (hx : ∀ i, ‖x i‖ ≤ ρ) (h : ∀ d : Fin n →₀ ℕ, ‖coeff d F‖ * ρ ^ d.degree ≤ B) : ‖sm x F‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg B0 fun d => le_trans (by
    rw [norm_mul, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow]
    gcongr with i
    exact hx i) (h d)
def GRg (p n : ℕ) [Fact p.Prime] : Subring (PS n ℂ_[p]) := (exists_subring_hasPolynomialGrowthCoeff ℂ_[p] n).choose
theorem mem_polyGrowthRing_iff : F ∈ GRg p n ↔ HasPolynomialGrowthCoeff F := (exists_subring_hasPolynomialGrowthCoeff ℂ_[p] n).choose_spec.1 F
theorem integralSeries_le_polyGrowthRing : IntS p n ≤ GRg p n := fun _ h => mem_polyGrowthRing_iff.2 (polynomialGrowth_of_mem_integralSeries h)
theorem C_mem_polyGrowthRing (c : ℂ_[p]) : .C c ∈ GRg p n := (exists_subring_hasPolynomialGrowthCoeff ℂ_[p] n).choose_spec.2.1 c
def discSeriesEval (hx : ∀ i, ‖x i‖ < 1) : GRg p n →+* ℂ_[p] where
  toFun F := sm x F.1
  map_one' := by simpa using sm_const₂ x (1 : ℂ_[p])
  map_zero' := by simpa using sm_const₂ x (0 : ℂ_[p])
  map_mul' a b := sm_mul hx (mem_polyGrowthRing_iff.1 a.2) (mem_polyGrowthRing_iff.1 b.2)
  map_add' a b := sm_add hx (mem_polyGrowthRing_iff.1 a.2) (mem_polyGrowthRing_iff.1 b.2)
theorem aeval_mem_polyGrowthRing_and_seriesSum {σ : Type} (hx : ∀ i, ‖x i‖ < 1) {η : σ → PS n ℂ_[p]} (h : ∀ i, η i ∈ GRg p n) (T : MvPolynomial σ ℂ_[p]) :
    T.aeval η ∈ GRg p n ∧ sm x (T.aeval η) = T.eval fun i => sm x (η i) := by
  induction T using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]; exact ⟨C_mem_polyGrowthRing c, sm_const₂ x c⟩
  | add a b u v => rw [map_add, map_add, sm_add hx (mem_polyGrowthRing_iff.1 u.1) (mem_polyGrowthRing_iff.1 v.1), u.2, v.2]; exact ⟨add_mem u.1 v.1, rfl⟩
  | mul_X a i u => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, sm_mul hx (mem_polyGrowthRing_iff.1 u.1) (mem_polyGrowthRing_iff.1 (h i)), u.2]; exact ⟨mul_mem u.1 (h i), rfl⟩
theorem coe_mvPolynomial_eq_aeval_X {S : Type} [CommRing S] (T : MvPolynomial (Fin n) S) : (T : PS n S) = T.aeval MvPowerSeries.X := by
  induction T using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, MvPolynomial.coe_C]; rfl
  | add a b u v => rw [map_add, MvPolynomial.coe_add, u, v]
  | mul_X a i u => rw [map_mul, MvPolynomial.coe_mul, u, MvPolynomial.aeval_X, MvPolynomial.coe_X]
theorem coe_mem_polyGrowthRing_and_seriesSum (hx : ∀ i, ‖x i‖ < 1) (T : MvPolynomial (Fin n) ℂ_[p]) : (T : PS n ℂ_[p]) ∈ GRg p n ∧ sm x (T : PS n ℂ_[p]) = T.eval x := by
  simpa only [← coe_mvPolynomial_eq_aeval_X, seriesSum_X] using aeval_mem_polyGrowthRing_and_seriesSum hx (fun i => integralSeries_le_polyGrowthRing (X_mem_integralSeries₂ i)) T
def ct {S : Type} [CommRing S] (D : ℕ) (F : PS n S) : MvPolynomial (Fin n) S := ∑ γ ∈ (Finsupp.finite_of_degree_lt D).toFinset, .monomial γ (coeff γ F)
theorem coeff_degreeTruncation {S : Type} [CommRing S] (D : ℕ) (F : PS n S) (γ) : (ct D F).coeff γ = if γ.degree < D then coeff γ F else 0 := by
  simp [ct, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
theorem eventually_norm_seriesSum_sub_truncation_le (g : F ∈ GRg p n) (r0 : 0 ≤ ρ) (r : ρ < 1) (e : 0 < ε) : ∀ᶠ D in atTop, ∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ ≤ ρ) → ‖sm x F - (ct D F).eval x‖ ≤ ε := by
  obtain ⟨B, k, h⟩ := mem_polyGrowthRing_iff.1 g
  have t : Tendsto (fun d : ℕ => B * (2 : ℝ) ^ k * (d ^ k * ρ ^ d)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := ρ) (by rwa [abs_of_nonneg r0])).const_mul (B * 2 ^ k)
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (by positivity)
  obtain ⟨D₀, a⟩ := eventually_atTop.1 ((t.eventually_le_const e).and (eventually_ge_atTop 2))
  filter_upwards [eventually_ge_atTop D₀] with D l x hx
  have hx' := fun i => (hx i).trans_lt r
  rw [← (coe_mem_polyGrowthRing_and_seriesSum hx' _).2]
  refine le_of_eq_of_le (congrArg _ ((discSeriesEval hx').map_sub ⟨F, g⟩ ⟨_, (coe_mem_polyGrowthRing_and_seriesSum hx' _).1⟩).symm) (norm_seriesSum_le_of_coeff_bound e.le hx fun d => ?_)
  change ‖coeff d (F - _)‖ * _ ≤ _
  rw [map_sub, MvPolynomial.coeff_coe, coeff_degreeTruncation]
  split_ifs with c
  · simp [e.le]
  obtain ⟨a, b⟩ := a d.degree (by omega)
  have b : (2 : ℝ) ≤ d.degree := by exact_mod_cast b
  refine le_trans ?_ a
  rw [sub_zero, mul_assoc, ← mul_assoc (2 ^ k : ℝ), ← mul_pow, ← mul_assoc]
  gcongr
  exact (h d).trans (by gcongr; linarith)
theorem gauss_norm_coeff_mul_pow_le_of_values_le (g : F ∈ GRg p n) {w : ℂ_[p]} (w0 : w ≠ 0) (w1 : ‖w‖ < 1) (h : ∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ ≤ ‖w‖) → ‖sm x F‖ ≤ B) (d) :
    ‖coeff d F‖ * ‖w‖ ^ d.degree ≤ B :=
  gauss_polycircleCoefficientBound p n (coeff · F) w B w0 (fun x hx => ⟨_, ((mem_polyGrowthRing_iff.1 g).summable fun i => (hx i).trans_lt w1).hasSum, h x hx⟩) d
theorem norm_eval_one_le_of_no_root_in_disc (P : Polynomial ℂ_[p]) (h : ∀ t, ‖t‖ ≤ 1 → P.eval t ≠ 0) : ‖P.eval 1‖ ≤ ‖P.eval 0‖ := by
  induction hn : P.natDegree generalizing P with
  | zero => rw [Polynomial.eq_C_of_natDegree_eq_zero hn]; simp
  | succ m ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    have q : Q ≠ 0 := by rintro rfl; simp at hn
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) q, Polynomial.natDegree_X_sub_C] at hn
    have l : 1 ≤ ‖r‖ := le_of_not_ge fun l => h r l hr
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul, zero_sub, norm_neg] at h ⊢
    exact mul_le_mul (padicComplex_norm_sub_le (by rwa [norm_one]) le_rfl) (ih Q (fun t a => right_ne_zero_of_mul (h t a)) (by omega)) (norm_nonneg _) (norm_nonneg _)
theorem pi_norm_lt_one_of_forall (hx : ∀ i, ‖x i‖ < 1) : ‖x‖ < 1 := (pi_norm_lt_iff one_pos).2 hx
theorem series_sum_zero_eq_coeff_zero (F : PS n ℂ_[p]) : sm 0 F = coeff 0 F := by
  rw [sm, tsum_eq_single 0 fun d h => by
    obtain ⟨i, a⟩ := Finsupp.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow a), mul_zero]]
  simp
theorem series_without_small_values : SeriesWithoutSmallValues := fun p n _ u ε e hu h => by
  have g := integralSeries_le_polyGrowthRing (mem_intS.2 hu)
  have h : ∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ < 1) → ε ≤ ‖sm x u‖ := h
  have z : ε ≤ ‖coeff 0 u‖ := series_sum_zero_eq_coeff_zero u ▸ h 0 (by simp)
  have z0 : coeff 0 u ≠ 0 := norm_pos_iff.1 (e.trans_le z)
  have a : ∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ < 1) → ‖sm x u‖ ≤ ‖coeff 0 u‖ := fun x hx => by
    obtain ⟨D, c⟩ := (eventually_norm_seriesSum_sub_truncation_le g (norm_nonneg x) (pi_norm_lt_one_of_forall hx) (half_pos e)).exists
    let P : Polynomial ℂ_[p] := (ct D u).aeval fun i => Polynomial.C (x i) * Polynomial.X
    have v : ∀ t, P.eval t = (ct D u).eval fun i => x i * t := fun t => by
      unfold P; generalize ct D u = T
      induction T using MvPolynomial.induction_on <;> simp [*]
    have l : ∀ t : ℂ_[p], ‖t‖ ≤ 1 → ∀ i, ‖x i * t‖ ≤ ‖x‖ := fun t a i => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) a).trans (norm_le_pi_norm x i)
    have r := norm_eval_one_le_of_no_root_in_disc P fun t a z => by
      have := c _ (l t a)
      rw [← v, z, sub_zero] at this
      linarith [h _ fun i => (l t a i).trans_lt (pi_norm_lt_one_of_forall hx)]
    have c1 := c _ (l 1 norm_one.le)
    have c0 := c _ (l 0 (by simp))
    rw [← v] at c0 c1
    simp only [mul_one, mul_zero] at c0 c1
    rw [show (fun _ => 0 : Fin n → ℂ_[p]) = 0 from rfl, series_sum_zero_eq_coeff_zero] at c0
    have := gg_add (c1.trans (by linarith)) (r.trans (show _ ≤ ‖coeff 0 u‖ by simpa using padicComplex_norm_sub_le (le_refl ‖coeff 0 u‖) (c0.trans (by linarith))))
    simpa using this
  have b : ∀ β, ‖coeff β u‖ ≤ ‖coeff 0 u‖ := fun β => le_of_not_gt fun l => by
    have n0 := norm_pos_iff.2 z0
    obtain ⟨L, L1, L0⟩ := (((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div n0).2 l)).eventually_gt_atTop ((p : ℝ) ^ β.degree)).and (eventually_ne_atTop 0)).exists
    obtain ⟨w, w0, w1, wL⟩ := exists_norm_pow_eq_inv_prime p L0
    have := pow_le_pow_left₀ (by positivity) (gauss_norm_coeff_mul_pow_le_of_values_le g w0 w1 (fun x hx => a x fun i => (hx i).trans_lt w1) β) L
    have q := one_lt_cast_prime_real₂ (p := p)
    rw [mul_pow, ← pow_mul, mul_comm β.degree, pow_mul, wL, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at this
    rw [div_pow, lt_div_iff₀ (by positivity)] at L1
    linarith
  have c0 : MvPowerSeries.constantCoeff u = coeff 0 u := rfl
  have m : .C (coeff 0 u)⁻¹ * u ∈ IntS p n := fun β => by
    rw [MvPowerSeries.coeff_C_mul, norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (b β) (norm_nonneg _)
  have i := hensel_int (.C (coeff 0 u) * u⁻¹) (.C (.C (coeff 0 u)⁻¹ * u) * .X - 1) (fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
      exact sub_mem (mul_mem m (by split_ifs; exacts [one_mem _, zero_mem _])) (by split_ifs; exacts [one_mem _, zero_mem _]))
    (by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ z0, MvPowerSeries.mul_inv_cancel _ z0]; simp)
    (by rw [map_mul, MvPowerSeries.constantCoeff_inv, MvPowerSeries.constantCoeff_C, c0, mul_inv_cancel₀ z0, norm_one])
    (by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul_X, sub_zero, Polynomial.eval_C, map_mul,
        MvPowerSeries.constantCoeff_C, c0, inv_mul_cancel₀ z0, norm_one])
  intro β
  have := i β
  rw [MvPowerSeries.coeff_C_mul, norm_mul] at this
  rw [← one_div, le_div_iff₀' e]
  exact (mul_le_mul_of_nonneg_right z (norm_nonneg _)).trans this
def SmallUpToDegree (p n : ℕ) [Fact p.Prime] (L : ℕ) (ε : NNReal) : Submodule (IntS p n) (PS n ℂ_[p]) where
  carrier := {F | ∀ β : Fin n →₀ ℕ, β.degree ≤ L → ‖coeff β F‖ ≤ ε}
  zero_mem' _ _ := by simp
  add_mem' a b β l := by rw [map_add]; exact gg_add (a β l) (b β l)
  smul_mem' c F a β l := by
    change ‖coeff β (c.1 * F)‖ ≤ _
    rw [MvPowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ε.2 fun y m => ?_
    have e : y.1 + y.2 = β := by simpa using m
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (c.2 _)).trans (a _ (by rw [← e, map_add] at l; omega))
theorem add_two_pow_mul_pow_le {A L : ℕ} {q : ℝ} (L0 : L ≠ 0) (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (e : ρ ^ L = q⁻¹) (l : 2 ^ A ≤ q) (d : ℕ) : ((d : ℝ) + 2) ^ A * ρ ^ d ≤ (3 * L) ^ A := by
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) l
  have a : d + 2 ≤ 3 * L * 2 ^ (d / L) := by
    have := Nat.lt_mul_div_succ d (Nat.pos_of_ne_zero L0)
    have b := (d / L).lt_two_pow_self
    have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt b)
    have : 1 ≤ L * 2 ^ (d / L) := Nat.mul_pos (Nat.pos_of_ne_zero L0) (by positivity)
    rw [mul_assoc]; simp only [Nat.succ_eq_add_one] at *; omega
  have a : (d : ℝ) + 2 ≤ 3 * L * 2 ^ (d / L) := by exact_mod_cast a
  have b : ρ ^ d ≤ (q ^ (d / L))⁻¹ := by rw [← inv_pow, ← e, ← pow_mul]; exact pow_le_pow_of_le_one r0 r1 (Nat.mul_div_le d L)
  calc _ ≤ (3 * L * 2 ^ (d / L)) ^ A * (q ^ (d / L))⁻¹ := by gcongr
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul, mul_comm _ A, pow_mul, mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (mul_inv_le_one_of_le₀ (by gcongr) (by positivity))
theorem add_two_pow_mul_pow_le_pow {A w q t G d : ℕ} (a : 4 ^ A ≤ q) (b : n + 2 ≤ q) (c : 4 * A + 2 * w + 2 ≤ t) (e : G ≤ q + t) (f : d ≤ n * G) : (d + 2) ^ A * q ^ w ≤ q ^ t := by
  have t2 := t.lt_two_pow_self
  have u : q + t ≤ q * t := by nlinarith
  have v : d + 2 ≤ q ^ 2 * 2 ^ t := by
    calc d + 2 ≤ (n + 2) * (q * t) := by nlinarith [Nat.mul_le_mul_left n (e.trans u)]
      _ ≤ q * (q * 2 ^ t) := by gcongr
      _ = _ := by ring
  refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
  calc _ ≤ ((q ^ 2 * 2 ^ t) ^ A * q ^ w) ^ 2 := by gcongr
    _ = q ^ (4 * A + 2 * w) * (4 ^ A) ^ t := by rw [show (4 ^ A) ^ t = 2 ^ (2 * A * t) by rw [pow_mul, pow_mul]; rfl]; ring
    _ ≤ q ^ t * q ^ t := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by gcongr)
    _ = _ := by ring

end TranscendenceDegreeOne.E
