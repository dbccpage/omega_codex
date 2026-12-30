import Mathlib

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter Topology PowerSeries IsUltrametricDist
theorem eq_sup {F : Type} {B : Set F} {f : F → ℝ} {M d q : ℝ} (d0 : 0 ≤ d) (q0 : 0 ≤ q) (q1 : q < 1) (h : ∀ b ∈ B, f b ≤ M) (k : ∀ b ∈ B, ∃ b' ∈ B, f b ≤ max d (q * f b')) : ∀ b ∈ B, f b ≤ d := by
  have a : ∀ n : ℕ, ∀ b ∈ B, f b ≤ max d (q ^ n * M) := fun n => by
    induction n with
    | zero => exact fun b m => by simpa using .inr (h b m)
    | succ n ih =>
      intro b m
      obtain ⟨b', m', e⟩ := k b m
      refine e.trans (max_le (le_max_left _ _) ((mul_le_mul_of_nonneg_left (ih b' m') q0).trans ?_))
      rw [mul_max_of_nonneg _ _ q0, pow_succ', mul_assoc]
      exact max_le_max_right _ (mul_le_of_le_one_left d0 q1.le)
  intro b m
  have t : Tendsto (fun n : ℕ => max d (q ^ n * M)) atTop (𝓝 (max d (0 * M))) := tendsto_const_nhds.max ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const M)
  simpa [d0] using ge_of_tendsto' t fun n => a n b m
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {r : ℝ} {ε η : PowerSeries K} {h h' : K}
def eq_B (r c : ℝ) (f : PowerSeries K) : Prop := ∀ n, ‖coeff n f‖ ≤ c * r ^ n
theorem eq_div (r0 : 0 ≤ r) (e : eq_B r 1 ε) (e0 : ‖constantCoeff ε‖ = 1) {c : ℝ} {k : PowerSeries K} (b : eq_B r c (ε * k)) : eq_B r c k := fun n => by
  have c0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (b 0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := b n
    rcases n with _ | n
    · simpa [e0] using this
    rw [← one_mul ‖_‖, ← e0, ← norm_mul, show constantCoeff ε * coeff (n + 1) k = coeff (n + 1) (ε * k) + -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff (p.1 + 1) ε * coeff p.2 k by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp]
    refine (norm_add_le_max _ _).trans (max_le this ?_)
    rw [norm_neg]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun p m => ?_
    have m := Finset.HasAntidiagonal.mem_antidiagonal.1 m
    rw [norm_mul, ← m]
    exact (mul_le_mul (e _) (ih _ (by omega)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
omit [IsUltrametricDist K] in
theorem norm_mul_pow_le_of_norm_le_geometric {c : ℝ} {f : ℕ → K} (b : ∀ n, ‖f n‖ ≤ c * r ^ n) (n : ℕ) : ‖f n * h ^ n‖ ≤ c * (r * ‖h‖) ^ n := by
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b n) (by positivity)
omit [IsUltrametricDist K] in
theorem summable_norm_mul_pow_of_norm_le_geometric (r0 : 0 ≤ r) (q : r * ‖h‖ < 1) {c : ℝ} {f : ℕ → K} (b : ∀ n, ‖f n‖ ≤ c * r ^ n) : Summable fun n => ‖f n * h ^ n‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (norm_mul_pow_le_of_norm_le_geometric b) ((summable_geometric_of_lt_one (by positivity) q).mul_left c)
omit [IsUltrametricDist K] in
theorem eq_sc {f : PowerSeries K} {a : K} (s : HasSum (fun n => coeff n f * h ^ n) a) (c : K) : HasSum (fun n => coeff n (f - C c) * h ^ n) (a - c) := by
  have : HasSum (fun n => coeff n (C c) * h ^ n) _ := hasSum_single 0 fun n o => by simp [coeff_C, o]
  simpa [sub_mul] using s.sub this
def eq_c (η f : PowerSeries K) (n : ℕ) : K := constantCoeff ((fun g => η * derivative (R := K) g)^[n] f) / n.factorial
omit [IsUltrametricDist K] in
theorem eq_cs [CharZero K] {ψ : PowerSeries K} (e : η * derivative (R := K) ψ = 1) (z : constantCoeff ψ = 0) (c : K) (k : PowerSeries K) (n : ℕ) : eq_c η (ψ * k + C c) (n + 1) = eq_c η k n := by
  have w : (fun g => η * derivative (R := K) g)^[n + 1] (ψ * k + C c) = ψ * (fun g => η * derivative (R := K) g)^[n + 1] k + C (n + 1 : K) * (fun g => η * derivative (R := K) g)^[n] k := by
    induction n with
    | zero =>
      simp only [zero_add, Function.iterate_one, Function.iterate_zero, id, map_add, Derivation.leibniz, derivative_C, smul_eq_mul, Nat.cast_zero, map_one]
      linear_combination k * e
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ (n + 1), Function.iterate_succ_apply' _ n, Nat.cast_succ, map_add C (n + 1 : K), map_one]
      generalize (fun g => η * derivative (R := K) g)^[n] k = w
      rw [map_add, Derivation.leibniz _ ψ, Derivation.leibniz _ (C _), derivative_C]
      simp only [smul_eq_mul]
      linear_combination η * derivative (R := K) w * e
  have f : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have := Nat.cast_add_one_ne_zero (R := K) n
  rw [eq_c, eq_c, w, map_add, map_mul, map_mul, z, constantCoeff_C, Nat.factorial_succ]
  push_cast
  field_simp
  ring
theorem powerSeries_change_of_parameter [CharZero K] [CompleteSpace K] (r1 : 1 ≤ r) (q : r * ‖h‖ < 1) (l : ‖h'‖ ≤ ‖h‖) (e : ∀ n, ‖coeff n ε‖ ≤ 1) (e0 : ‖constantCoeff ε‖ = 1) (i : η * derivative (R := K) (X * ε) = 1)
    (s : HasSum (fun n => coeff n (X * ε) * h ^ n) h') {c : ℝ} {f : PowerSeries K} {a : K} (b : eq_B r c f) (t : HasSum (fun n => coeff n f * h ^ n) a) : HasSum (fun n => eq_c η f n * h' ^ n) a := by
  have r0 : 0 ≤ r := zero_le_one.trans r1
  have o : ∀ n, (1 : ℝ) ≤ 1 * r ^ n := fun n => by rw [one_mul]; exact one_le_pow₀ r1
  have s1 : eq_B r 1 (X * ε) := fun n => le_trans (by rcases n with _ | n <;> simp [coeff_succ_X_mul, e]) (o n)
  have key : ∀ n c f a, eq_B r c f → HasSum (fun n => coeff n f * h ^ n) a → ‖eq_c η f n‖ ≤ c * r ^ n ∧ ‖∑ i ∈ Finset.range n, eq_c η f i * h' ^ i - a‖ ≤ c * (r * ‖h‖) ^ n := fun n => by
    induction n with
    | zero =>
      intro c f a b t
      have c0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (b 0)
      refine ⟨by simpa [eq_c] using b 0, ?_⟩
      rw [Finset.sum_range_zero, zero_sub, norm_neg, ← t.tsum_eq, pow_zero, mul_one]
      exact norm_tsum_le_of_forall_le fun n => (norm_mul_pow_le_of_norm_le_geometric b n).trans (mul_le_of_le_one_right c0 (pow_le_one₀ (by positivity) q.le))
    | succ n ih =>
      intro c f a b t
      obtain ⟨k, hk⟩ : ∃ k, ε * k = mk fun n => coeff (n + 1) f := ⟨ε⁻¹ * mk fun n => coeff (n + 1) f, by rw [← mul_assoc, PowerSeries.mul_inv_cancel ε fun o => by simp [o] at e0, one_mul]⟩
      have bk : eq_B r (c * r) k := eq_div r0 (fun n => (e n).trans (o n)) e0 fun n => by rw [hk, coeff_mk, mul_assoc, ← pow_succ']; exact b _
      have f1 : f - C (constantCoeff f) = X * ε * k := by rw [mul_assoc, hk, sub_const_eq_X_mul_shift]
      have sk := summable_norm_mul_pow_of_norm_le_geometric r0 q bk
      have w := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_mul_pow_of_norm_le_geometric r0 q s1) sk
      rw [s.tsum_eq, tsum_congr (g := fun n => coeff n (f - C (constantCoeff f)) * h ^ n) (L := .unconditional ℕ) (f := fun n => ∑ x ∈ _, _) fun n => by
        rw [f1, coeff_mul n, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x m => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]; ring, (eq_sc t _).tsum_eq] at w
      obtain ⟨u1, u2⟩ := ih _ k _ bk sk.of_norm.hasSum
      have cs : ∀ n, eq_c η f (n + 1) = eq_c η k n := fun n => by rw [← eq_cs i (by simp) (constantCoeff f) k n, ← f1, sub_add_cancel]
      refine ⟨by rwa [cs, pow_succ', ← mul_assoc], ?_⟩
      rw [show ∑ i ∈ Finset.range (n + 1), eq_c η f i * h' ^ i - a = h' * (∑ i ∈ Finset.range n, eq_c η k i * h' ^ i - ∑' n, coeff n k * h ^ n) by
        rw [Finset.sum_range_succ', mul_sub, w, Finset.mul_sum, Finset.sum_congr rfl fun i _ => show eq_c η f (i + 1) * h' ^ (i + 1) = h' * (eq_c η k i * h' ^ i) by rw [cs]; ring]
        simp [eq_c]
        ring, norm_mul]
      exact (mul_le_mul l u2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  refine (hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_mul_pow_of_norm_le_geometric r0 ((mul_le_mul_of_nonneg_left l r0).trans_lt q) fun n => (key n c f a b t).1)).2 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (key n c f a b t).2) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) q).const_mul c)
end
variable {k F K : Type} [Field k] [Field F] [Algebra k F] [NormedField K] (D : Derivation k F F) (R B : Subring F) (ι : k → K)
structure eq_P (z : F → K) : Prop where
  cst : ∀ c, z (algebraMap k F c) = ι c
  one : z 1 = 1
  hom : ∀ a ∈ R, ∀ b ∈ R, z (a + b) = z a + z b ∧ z (a * b) = z a * z b
  le : ∀ b ∈ B, ‖z b‖ ≤ 1
structure eq_S (s t : F) : Prop where
  le : B ≤ R
  cst : ∀ c, algebraMap k F c ∈ R
  sB : s ∈ B
  tB : t ∈ B
  st : ∃ c, s = algebraMap k F c + t
  d0 : D s ≠ 0
  derivationDivMem₂ : ∀ a ∈ R, D a / D s ∈ R
  dB : ∀ a ∈ B, D a / D s ∈ B
  div : ∀ b ∈ B, ∃ c, ∃ b' ∈ B, b = algebraMap k F c + t * b'
def eq_t (s : F) (z : F → K) (a : F) : PowerSeries K := mk fun n => z ((fun b => D b / D s)^[n] a) / n.factorial
variable {D R B ι} {s t s' t' : F} {z u : F → K}
theorem eq_lip [IsUltrametricDist K] (S : eq_S D R B s t) (P : eq_P R B ι z) (U : eq_P R B ι u) (z1 : ‖z t‖ < 1) : ∀ b ∈ B, ‖u b - z b‖ ≤ ‖u s - z s‖ := by
  refine eq_sup (B := (B : Set F)) (M := 2) (norm_nonneg _) (norm_nonneg _) z1 (fun b m => (norm_sub_le _ _).trans (by linarith [P.le b m, U.le b m])) fun b m => ?_
  obtain ⟨c, b', m', rfl⟩ := S.div b m
  obtain ⟨e, rfl⟩ := S.st
  have a := S.le S.tB
  have a' := S.le m'
  refine ⟨b', m', le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_max ((u t - z t) * u b') (z t * (u b' - z b'))).trans (max_le_max ?_ (norm_mul _ _).le))⟩
  · rw [(P.hom _ (S.cst c) _ (mul_mem a a')).1, (U.hom _ (S.cst c) _ (mul_mem a a')).1, (P.hom _ a _ a').2, (U.hom _ a _ a').2, P.cst, U.cst]
    ring
  · rw [(P.hom _ (S.cst e) _ a).1, (U.hom _ (S.cst e) _ a).1, P.cst, U.cst, add_sub_add_left_eq_sub, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (U.le _ m')
theorem eq_t0 (a : F) : constantCoeff (eq_t D s z a) = z a := by simp [eq_t, ← coeff_zero_eq_constantCoeff_apply]
variable [CharZero K]
theorem derivative_taylorSeries₃ (a : F) : derivative (R := K) (eq_t D s z a) = eq_t D s z (D a / D s) := by
  ext n
  have f : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have := Nat.cast_add_one_ne_zero (R := K) n
  rw [coeff_derivative, eq_t, eq_t, coeff_mk, coeff_mk, Function.iterate_succ_apply, Nat.factorial_succ]
  push_cast
  field_simp
omit [NormedField K] [CharZero K] in
theorem eq_st [Field K] [CharZero K] {f g : PowerSeries K} {n : ℕ} (h : coeff n (derivative (R := K) f) = coeff n (derivative (R := K) g)) : coeff (n + 1) f = coeff (n + 1) g := by
  rw [coeff_derivative, coeff_derivative] at h
  exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) h
variable (S : eq_S D R B s t) (P : eq_P R B ι z)
include S P
theorem taylorSeries_add_of_mem {a b : F} (ha : a ∈ R) (hb : b ∈ R) : eq_t D s z (a + b) = eq_t D s z a + eq_t D s z b := by
  ext n
  induction n generalizing a b with
  | zero => simpa [eq_t0] using (P.hom a ha b hb).1
  | succ n ih => exact eq_st (by rw [map_add, derivative_taylorSeries₃, derivative_taylorSeries₃, derivative_taylorSeries₃, map_add D, add_div, ih (S.derivationDivMem₂ a ha) (S.derivationDivMem₂ b hb)])
theorem taylorSeries_mul_of_mem {a b : F} (ha : a ∈ R) (hb : b ∈ R) : eq_t D s z (a * b) = eq_t D s z a * eq_t D s z b := by
  ext n
  induction n generalizing a b with
  | zero => simpa [eq_t0] using (P.hom a ha b hb).2
  | succ n ih =>
    refine eq_st ?_
    rw [Derivation.leibniz, derivative_taylorSeries₃, derivative_taylorSeries₃, derivative_taylorSeries₃, D.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc, taylorSeries_add_of_mem S P (mul_mem ha (S.derivationDivMem₂ b hb)) (mul_mem hb (S.derivationDivMem₂ a ha)), map_add,
      ih ha (S.derivationDivMem₂ b hb), ih hb (S.derivationDivMem₂ a ha), map_add, smul_eq_mul, smul_eq_mul]
theorem taylorSeries_eq_C_of_deriv_eq_zero {a : F} (h : D a = 0) : eq_t D s z a = C (z a) := by
  have : eq_t D s z 0 = 0 := by simpa using taylorSeries_add_of_mem S P (zero_mem R) (zero_mem R)
  ext n
  rcases n with _ | n
  · simp [eq_t0]
  · exact eq_st (by rw [derivative_taylorSeries₃, h, zero_div, this, derivative_C])
theorem eq_t1 : eq_t D s z 1 = 1 := by rw [taylorSeries_eq_C_of_deriv_eq_zero S P D.map_one_eq_zero, P.one, map_one]
theorem eq_tt {a : F} (h : D a = D s) : eq_t D s z a = C (z a) + X := by
  ext n
  rcases n with _ | n
  · simp [eq_t0]
  · exact eq_st (by rw [derivative_taylorSeries₃, h, div_self S.d0, eq_t1 S P, map_add, derivative_C, derivative_X, zero_add])
theorem norm_coeff_taylorSeries_le_one [IsUltrametricDist K] (z1 : ‖z t‖ < 1) (n : ℕ) : ∀ b ∈ B, ‖coeff n (eq_t D s z b)‖ ≤ 1 := by
  induction n with
  | zero => simpa [eq_t0] using P.le
  | succ n ih =>
    refine eq_sup (B := (B : Set F)) (M := 1 / ‖((n + 1).factorial : K)‖) zero_le_one (norm_nonneg _) z1 (fun b m => ?_) fun b m => ?_
    · rw [eq_t, coeff_mk, norm_div]
      exact div_le_div_of_nonneg_right (P.le _ (Set.MapsTo.iterate (s := (B : Set F)) S.dB _ m)) (norm_nonneg _)
    obtain ⟨c, b', m', rfl⟩ := S.div b m
    obtain ⟨e, he⟩ := S.st
    have a := S.le S.tB
    have a' := S.le m'
    refine ⟨b', m', ?_⟩
    rw [taylorSeries_add_of_mem S P (S.cst c) (mul_mem a a'), taylorSeries_mul_of_mem S P a a', taylorSeries_eq_C_of_deriv_eq_zero S P (D.map_algebraMap c), eq_tt S P (a := t) (by simp [he]), add_mul, map_add, map_add, coeff_C, if_neg n.succ_ne_zero, zero_add,
      coeff_C_mul, coeff_succ_X_mul, add_comm]
    exact (norm_add_le_max _ _).trans (max_le_max (ih _ m') (norm_mul _ _).le)
omit [CharZero K] in
theorem norm_deriv_div_deriv_eq_one (S' : eq_S D R B s' t') : ‖z (D s' / D s)‖ = 1 := by
  have a := S.dB _ S'.sB
  have b := S'.dB _ S.sB
  have := congrArg norm (P.hom _ (S.le a) _ (S.le b)).2
  rw [div_mul_div_cancel₀ S.d0, div_self S'.d0, P.one, norm_one, norm_mul] at this
  exact (P.le _ a).antisymm (this.le.trans (mul_le_of_le_one_right (norm_nonneg _) (P.le _ b)))
theorem hasSum_taylorSeries_change_of_parameter [IsUltrametricDist K] [CompleteSpace K] (S' : eq_S D R B s' t') (U : eq_P R B ι u) (z1 : ‖z t‖ < 1) {ρ c : ℝ} (l : ‖u s - z s‖ < ρ) (b1 : ‖coeff 1 (eq_t D s z s)‖ * ρ ^ 1 ≤ 1)
    (h1 : HasSum (fun n => coeff n (eq_t D s z s') * (u s - z s) ^ n) (u s')) {a : F} (m : a ∈ R) (b : ∀ n, ‖coeff n (eq_t D s z a)‖ * ρ ^ n ≤ c)
    (h : HasSum (fun n => coeff n (eq_t D s z a) * (u s - z s) ^ n) (u a)) : HasSum (fun n => coeff n (eq_t D s' z a) * (u s' - z s') ^ n) (u a) := by
  have ρ0 : 0 < ρ := (norm_nonneg _).trans_lt l
  have ρ1 : ρ ≤ 1 := by simpa [eq_tt S P rfl, coeff_C] using b1
  have e := S.le (S'.dB _ S.sB)
  have it : ∀ n, ∀ a ∈ R, (fun g => eq_t D s z (D s / D s') * derivative (R := K) g)^[n] (eq_t D s z a) = eq_t D s z ((fun b => D b / D s')^[n] a) := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro a m
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih _ (S'.derivationDivMem₂ a m), derivative_taylorSeries₃, ← taylorSeries_mul_of_mem S P e (S.derivationDivMem₂ a m), mul_comm, div_mul_div_cancel₀ S.d0]
  have f := sub_const_eq_X_mul_shift (eq_t D s z s')
  have := powerSeries_change_of_parameter (η := eq_t D s z (D s / D s')) (ε := mk fun n => coeff (n + 1) (eq_t D s z s')) ((one_le_inv₀ ρ0).2 ρ1) (by rwa [inv_mul_lt_iff₀ ρ0, mul_one]) (eq_lip S P U z1 _ S'.sB)
    (fun n => by rw [coeff_mk]; exact norm_coeff_taylorSeries_le_one S P z1 _ _ S'.sB) (by simpa [← coeff_zero_eq_constantCoeff_apply, eq_t] using norm_deriv_div_deriv_eq_one S P S')
    (by rw [← f, map_sub, derivative_C, sub_zero, derivative_taylorSeries₃, ← taylorSeries_mul_of_mem S P e (S.le (S.dB _ S'.sB)), div_mul_div_cancel₀ S'.d0, div_self S.d0, eq_t1 S P])
    (by rw [← f, eq_t0]; exact eq_sc h1 _) (c := c) (fun n => by rw [inv_pow, le_mul_inv_iff₀ (pow_pos ρ0 n)]; exact b n) h
  simp only [eq_c, it _ a m, eq_t0] at this
  simpa only [eq_t, coeff_mk] using this
end ProPGrothendieck.CurveTowers.O
