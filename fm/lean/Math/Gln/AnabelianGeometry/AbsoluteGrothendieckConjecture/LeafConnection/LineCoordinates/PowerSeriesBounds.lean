import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
open PowerSeries Filter Topology
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC]

def coeffBoundedAtRadius (ρ : ℝ) (f : PowerSeries CC) (K : ℝ) : Prop := ∀ n, ‖coeff n f‖ * ρ ^ n ≤ K

theorem c1_le_iff {ρ : ℝ} {f : PowerSeries CC} {K : ℝ} : BoundedOnClosedDisc ρ f K ↔ IsRestricted ρ f ∧ coeffBoundedAtRadius ρ f K := by
  rw [isRestricted_iff']; rfl

theorem c1_bd_nn {ρ : ℝ} {f : PowerSeries CC} {K : ℝ} (h : coeffBoundedAtRadius ρ f K) : 0 ≤ K :=
  le_trans (by positivity) (h 0)

theorem c1_bd_mono {ρ : ℝ} {f : PowerSeries CC} {K L : ℝ} (h : coeffBoundedAtRadius ρ f K) (hl : K ≤ L) : coeffBoundedAtRadius ρ f L :=
  fun n => (h n).trans hl

theorem c1_bd_neg {ρ : ℝ} {f : PowerSeries CC} {K : ℝ} (h : coeffBoundedAtRadius ρ f K) : coeffBoundedAtRadius ρ (-f) K :=
  fun n => by simpa using h n

theorem c1_bd_one (ρ : ℝ) : coeffBoundedAtRadius ρ (1 : PowerSeries CC) 1 := fun n => by
  rw [coeff_one]; split_ifs with h <;> simp [h]

theorem c1_bd_X {ρ : ℝ} (h : 0 ≤ ρ) : coeffBoundedAtRadius ρ (X : PowerSeries CC) ρ := fun n => by
  rw [coeff_X]; split_ifs with h' <;> simp [h', h]

theorem isRestricted_powerSeries_X (ρ : ℝ) : IsRestricted ρ (X : PowerSeries CC) := isRestricted_monomial ρ 1 1

theorem exists_coeffBoundedAtRadius_of_isRestricted {ρ : ℝ} {f : PowerSeries CC} (h : IsRestricted ρ f) : ∃ K, 0 < K ∧ coeffBoundedAtRadius ρ f K := by
  obtain ⟨K, hK⟩ := ((isRestricted_iff' ρ f).1 h).bddAbove_range
  exact ⟨max K 1, by positivity, fun n => (hK ⟨n, rfl⟩).trans (le_max_left _ _)⟩

theorem isRestricted_of_coeffBoundedAtRadius {ρ σ : ℝ} {f : PowerSeries CC} {K : ℝ} (h : coeffBoundedAtRadius σ f K) (h0 : 0 ≤ ρ) (hl : ρ < σ) :
    IsRestricted ρ f := by
  have hσ : 0 < σ := h0.trans_lt hl
  rw [isRestricted_iff']
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h0 hσ.le) ((div_lt_one hσ).2 hl)).const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) ht
  have e : ‖coeff n f‖ * ρ ^ n = ‖coeff n f‖ * σ ^ n * (ρ / σ) ^ n := by
    rw [div_pow]; field_simp
  rw [e]; exact mul_le_mul_of_nonneg_right (h n) (by positivity)

theorem c1_bd_small {ρ σ : ℝ} {f : PowerSeries CC} {K : ℝ} (h : coeffBoundedAtRadius σ f K) (hf : constantCoeff f = 0)
    (h0 : 0 ≤ ρ) (hσ : 0 < σ) (hl : ρ ≤ σ) : coeffBoundedAtRadius ρ f (K * (ρ / σ)) := fun n => by
  have hK := c1_bd_nn h
  rcases n with _ | n
  · simp [hf]; positivity
  have e : ‖coeff (n + 1) f‖ * ρ ^ (n + 1) = ‖coeff (n + 1) f‖ * σ ^ (n + 1) * ((ρ / σ) * (ρ / σ) ^ n) := by
    rw [← pow_succ', div_pow]; field_simp
  rw [e]
  refine mul_le_mul (h _) ?_ (by positivity) hK
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ((div_le_one hσ).2 hl))

theorem c1_bd_mono_r {ρ σ : ℝ} {f : PowerSeries CC} {K : ℝ} (h : coeffBoundedAtRadius σ f K) (h0 : 0 ≤ ρ) (hl : ρ ≤ σ) :
    coeffBoundedAtRadius ρ f K := fun n => le_trans (by gcongr) (h n)

theorem c1_pow_le {a b C : ℝ} (hb : 0 < b) (h : ∀ n : ℕ, a ^ n ≤ C * b ^ n) : a ≤ b := by
  by_contra hl
  push Not at hl
  have h1 : 1 < a / b := (one_lt_div hb).2 hl
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
  rw [div_pow, lt_div_iff₀ (by positivity)] at hn
  exact absurd (h n) hn.not_ge

theorem c1_coeff_pow_lt {z : PowerSeries CC} (hz : constantCoeff z = 0) {n k : ℕ} (h : n < k) :
    coeff n (z ^ k) = 0 :=
  X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hz) k) n h

theorem c1_coeff_pow_self {z : PowerSeries CC} (hz : constantCoeff z = 0) (n : ℕ) :
    coeff n (z ^ n) = coeff 1 z ^ n := by
  obtain ⟨y, rfl⟩ := X_dvd_iff.2 hz
  have h1 := coeff_X_pow_mul (y ^ n) n 0
  have h2 := coeff_X_pow_mul y 1 0
  simp only [zero_add, pow_one] at h1 h2
  rw [mul_pow, h1, h2]; simp

theorem c1_coeff_subst {z : PowerSeries CC} (hz : constantCoeff z = 0) (f : PowerSeries CC) (n : ℕ) :
    coeff n (f.subst z) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n (z ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hz)]
  refine (finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ fun k hk => ?_).trans (by simp only [smul_eq_mul])
  by_contra hn
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hn
  exact hk (by simp [c1_coeff_pow_lt hz hn])

theorem c1_cc_subst {z : PowerSeries CC} (hz : constantCoeff z = 0) (f : PowerSeries CC) :
    constantCoeff (f.subst z) = constantCoeff f := by
  have := c1_coeff_subst hz f 0
  simpa using this

theorem c1_c1_subst {z : PowerSeries CC} (hz : constantCoeff z = 0) (f : PowerSeries CC) :
    coeff 1 (f.subst z) = coeff 1 f * coeff 1 z := by
  rw [c1_coeff_subst hz]; simp [Finset.sum_range_succ, coeff_one]

variable [IsUltrametricDist CC]

theorem c1_add_le {x y : CC} {w K : ℝ} (hw : 0 ≤ w) (hx : ‖x‖ * w ≤ K) (hy : ‖y‖ * w ≤ K) :
    ‖x + y‖ * w ≤ K := by
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max x y) hw).trans ?_
  rw [max_mul_of_nonneg _ _ hw]; exact max_le hx hy

theorem c1_sum_le {ι : Type} (s : Finset ι) (x : ι → CC) {w K : ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K)
    (h : ∀ i ∈ s, ‖x i‖ * w ≤ K) : ‖∑ i ∈ s, x i‖ * w ≤ K :=
  Finset.sum_induction x (fun y => ‖y‖ * w ≤ K) (fun _ _ => c1_add_le hw) (by simpa using hK) h

theorem c1_sum_lt {ι : Type} (s : Finset ι) (x : ι → CC) {w K : ℝ} (hw : 0 ≤ w) (hK : 0 < K)
    (h : ∀ i ∈ s, ‖x i‖ * w < K) : ‖∑ i ∈ s, x i‖ * w < K :=
  Finset.sum_induction x (fun y => ‖y‖ * w < K)
    (fun _ _ ha hb => (c1_add_le hw (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt ha hb))
    (by simpa using hK) h

theorem c1_bd_add {ρ : ℝ} (h0 : 0 ≤ ρ) {f g : PowerSeries CC} {K : ℝ} (hf : coeffBoundedAtRadius ρ f K) (hg : coeffBoundedAtRadius ρ g K) :
    coeffBoundedAtRadius ρ (f + g) K := fun n => by
  rw [map_add]; exact c1_add_le (by positivity) (hf n) (hg n)

theorem c1_term {ρ : ℝ} (f g : PowerSeries CC) {i j n : ℕ} (h : i + j = n) :
    ‖coeff i f * coeff j g‖ * ρ ^ n = ‖coeff i f‖ * ρ ^ i * (‖coeff j g‖ * ρ ^ j) := by
  rw [← h, norm_mul, pow_add]; ring

theorem c1_bd_mul {ρ : ℝ} (h0 : 0 ≤ ρ) {f g : PowerSeries CC} {K L : ℝ} (hf : coeffBoundedAtRadius ρ f K) (hg : coeffBoundedAtRadius ρ g L) :
    coeffBoundedAtRadius ρ (f * g) (K * L) := fun n => by
  rw [coeff_mul]
  refine c1_sum_le _ _ (by positivity) (mul_nonneg (c1_bd_nn hf) (c1_bd_nn hg)) fun x hx => ?_
  rw [c1_term f g (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)]
  exact mul_le_mul (hf _) (hg _) (by positivity) (c1_bd_nn hf)

theorem c1_bd_pow {ρ : ℝ} (h0 : 0 ≤ ρ) {f : PowerSeries CC} {K : ℝ} (hf : coeffBoundedAtRadius ρ f K) (k : ℕ) :
    coeffBoundedAtRadius ρ (f ^ k) (K ^ k) := by
  induction k with
  | zero => simpa using c1_bd_one ρ
  | succ k ih => rw [pow_succ, pow_succ]; exact c1_bd_mul h0 ih hf

theorem isRestricted_powerSeries_pow {ρ : ℝ} {f : PowerSeries CC} (hf : IsRestricted ρ f) (k : ℕ) : IsRestricted ρ (f ^ k) := by
  induction k with
  | zero => simpa using isRestricted_one (R := CC) ρ
  | succ k ih => rw [pow_succ]; exact isRestricted.mul ρ ih hf

theorem c1_le_mul {ρ : ℝ} (h0 : 0 ≤ ρ) {f g : PowerSeries CC} {K L : ℝ} (hf : BoundedOnClosedDisc ρ f K) (hg : BoundedOnClosedDisc ρ g L) :
    BoundedOnClosedDisc ρ (f * g) (K * L) :=
  c1_le_iff.2 ⟨isRestricted.mul ρ (c1_le_iff.1 hf).1 (c1_le_iff.1 hg).1, c1_bd_mul h0 hf.2 hg.2⟩

theorem c1_le_pow {ρ : ℝ} (h0 : 0 ≤ ρ) {f : PowerSeries CC} {K : ℝ} (hf : BoundedOnClosedDisc ρ f K) (k : ℕ) :
    BoundedOnClosedDisc ρ (f ^ k) (K ^ k) :=
  c1_le_iff.2 ⟨isRestricted_powerSeries_pow (c1_le_iff.1 hf).1 k, c1_bd_pow h0 hf.2 k⟩

theorem c1_bd_subst {ρ σ : ℝ} (h0 : 0 ≤ ρ) {z f : PowerSeries CC} {K : ℝ} (hz : constantCoeff z = 0)
    (hb : coeffBoundedAtRadius ρ z σ) (hf : coeffBoundedAtRadius σ f K) : coeffBoundedAtRadius ρ (f.subst z) K := fun n => by
  rw [c1_coeff_subst hz]
  refine c1_sum_le _ _ (by positivity) (c1_bd_nn hf) fun k _ => ?_
  rw [norm_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (c1_bd_pow h0 hb k n) (norm_nonneg _)).trans (hf k)

theorem isRestricted_of_approx {ρ : ℝ} (h0 : 0 ≤ ρ) {f : PowerSeries CC}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g e, f = g + e ∧ IsRestricted ρ g ∧ coeffBoundedAtRadius ρ e ε) : IsRestricted ρ f := by
  rw [isRestricted_iff', Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, e, rfl, hg, he⟩ := h (ε / 2) (by positivity)
  filter_upwards [((isRestricted_iff' ρ g).1 hg).eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), map_add]
  exact (c1_add_le (by positivity) hn.le (he n)).trans_lt (half_lt_self hε)

omit [IsUltrametricDist CC] in
theorem c1_trunc {σ : ℝ} {f : PowerSeries CC} (hf : IsRestricted σ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Polynomial CC) (e : PowerSeries CC), f = P + e ∧ BoundedOnClosedDisc σ e ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((isRestricted_iff' σ f).1 hf).eventually (gt_mem_nhds hε))
  have hc : ∀ n, coeff n (f - (trunc N f : PowerSeries CC)) = if n < N then 0 else coeff n f := fun n => by
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc]; split_ifs <;> simp
  refine ⟨trunc N f, f - trunc N f, by ring, ?_, fun n => ?_⟩
  · refine ((isRestricted_iff' σ f).1 hf).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hc, if_neg (by omega)]
  · rw [hc]; split_ifs with h
    · simpa using hε.le
    · exact (hN n (by omega)).le

theorem isRestricted_polynomial_subst {ρ : ℝ} {z : PowerSeries CC} (hz : constantCoeff z = 0) (hr : IsRestricted ρ z)
    (P : Polynomial CC) : IsRestricted ρ ((P : PowerSeries CC).subst z) := by
  rw [subst_coe (HasSubst.of_constantCoeff_zero' hz)]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact isRestricted.add ρ hP hQ
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact isRestricted.mul ρ (isRestricted_C ρ a) (isRestricted_powerSeries_pow hr n)

theorem c1_le_subst {ρ σ : ℝ} (h0 : 0 ≤ ρ) {z f : PowerSeries CC} {K : ℝ} (hz : constantCoeff z = 0)
    (hb : BoundedOnClosedDisc ρ z σ) (hf : BoundedOnClosedDisc σ f K) : BoundedOnClosedDisc ρ (f.subst z) K := by
  refine c1_le_iff.2 ⟨isRestricted_of_approx h0 fun ε hε => ?_, c1_bd_subst h0 hz hb.2 hf.2⟩
  obtain ⟨P, e, rfl, he⟩ := c1_trunc (c1_le_iff.1 hf).1 hε
  exact ⟨_, _, subst_add (HasSubst.of_constantCoeff_zero' hz) _ _, isRestricted_polynomial_subst hz (c1_le_iff.1 hb).1 P,
    c1_bd_subst h0 hz hb.2 he.2⟩

theorem c1_bd_inv {x w : PowerSeries CC} (hx : constantCoeff x = 0) (hb : coeffBoundedAtRadius 1 x ‖coeff 1 x‖)
    (hw : w.subst x = X) : coeffBoundedAtRadius ‖coeff 1 x‖ w 1 := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h := c1_coeff_subst hx w n
  rw [hw, Finset.sum_range_succ, c1_coeff_pow_self hx, ← sub_eq_iff_eq_add', sub_eq_add_neg] at h
  rw [← norm_pow, ← norm_mul, ← h, ← mul_one ‖_‖]
  refine c1_add_le zero_le_one (by simpa using c1_bd_X (CC := CC) zero_le_one n) ?_
  rw [norm_neg]
  refine c1_sum_le _ _ zero_le_one zero_le_one fun k hk => ?_
  have := c1_bd_pow zero_le_one hb k n
  rw [one_pow, mul_one] at this
  rw [mul_one, norm_mul]
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (ih k (Finset.mem_range.1 hk))

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
