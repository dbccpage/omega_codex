import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Construction

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res PadicInt
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {φ : ℕ → ℂ_[p]} {ρ ε : ℝ} {z z₀ r a F F₀ μ ω κ : ℂ_[p]} {c : ℤ_[p]} {N : ℕ} {σ : padicAbsGaloisGroup p}
theorem norm_exp_eq_one_of_norm_le_inv_p (hp : p ≠ 2) {x : ℂ_[p]} (h : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖exp x‖ = 1 := norm_eq_one_of_norm_sub_one_lt₂ ((exp_norm ex_holds₂ hp norm_one.le h).trans_lt (h.trans_lt inv_prime_lt_one_real))
theorem norm_ratio_sub_one_sub_quadratic_term_le (hp : p ≠ 2) (h : Bd φ ρ) (n : ‖z‖ ≤ ρ) (s : IsSimpleZeroOfDlogForm c φ z) {δ B : ℝ} (un : ‖a / z - 1‖ ≤ δ) (d : δ ≤ (p : ℝ)⁻¹) (h1 : ‖N - zC p c‖ * δ ≤ B) (h2 : p * δ ^ 3 ≤ B) (h3 : B ≤ δ) (f : ‖F - exp (ser φ a)‖ ≤ B) :
    ‖a ^ N * F / (z ^ N * exp (ser φ z)) - 1 - ser (th (th φ)) z * (a / z - 1) ^ 2 / 2‖ ≤ B := by
  have := second_order_estimate_at_zero hp h n s un d h1 h2 h3
  rw [add_sub_cancel, mul_div_cancel₀ _ s.1] at this
  refine (congrArg norm (by ring)).trans_le (norm_add_le_of_norm_le_ultrametric₂ this ((norm_mul_le_of_norm_le_one (x := (a / z) ^ N / exp (ser φ z)) (le_of_eq ?_)).trans f))
  have e : ‖a / z‖ = 1 := norm_eq_one_of_norm_sub_one_lt₂ (un.trans_lt (d.trans_lt inv_prime_lt_one_real))
  rw [norm_div, norm_pow, e, norm_exp_eq_one_of_norm_le_inv_p hp (norm_ser_le_of_Bd h n), one_pow, div_one]
theorem norm_sub_div_le_one_iff_rescaled (z0 : z ≠ 0) (u : ‖z₀ / z - 1‖ < ‖μ‖) (v : ‖r / (z * μ) - 1‖ < 1) (a : ℂ_[p]) : (‖(a - z₀) / r‖ ≤ 1 ↔ ‖(a / z - 1) / μ‖ ≤ 1) ∧ (‖(a - z₀) / r‖ ≤ 1 → ‖(a / z - 1) / μ - (a - z₀) / r‖ < 1) := by
  have m0 := (norm_nonneg _).trans_lt u
  have m1 := norm_pos_iff.1 m0
  have v1 : ‖r / (z * μ)‖ = 1 := norm_eq_one_of_norm_sub_one_lt₂ v
  have r0 : r ≠ 0 := fun e => by simp [e] at v1
  have u' : ‖(z₀ / z - 1) / μ‖ < 1 := by rwa [norm_div, div_lt_one m0]
  have e : (a / z - 1) / μ = (a - z₀) / r * (r / (z * μ)) + (z₀ / z - 1) / μ := by field_simp; ring
  have n : ‖(a - z₀) / r * (r / (z * μ))‖ = ‖(a - z₀) / r‖ := by rw [norm_mul, v1, mul_one]
  rw [e]
  refine ⟨⟨fun k => norm_add_le_of_norm_le_ultrametric₂ (n.trans_le k) u'.le, fun k => n.symm.trans_le ((congrArg norm (add_sub_cancel_right _ _).symm).trans_le (ultrametric_norm_sub_le₂ k u'.le))⟩, fun k => ?_⟩
  exact (congrArg norm (by ring)).trans_lt (ultrametric_norm_add_lt₃ ((norm_mul_le_of_norm_le_one k).trans_lt v) u')
theorem norm_smul_sub_div_le_one_iff (z0 : z ≠ 0) (u : ‖z₀ / z - 1‖ < ‖μ‖) (v : ‖r / (z * μ) - 1‖ < 1) (h : σ ∈ padicInertiaSubgroup p) (fz : σ • z = z) (fμ : σ • μ = μ) (a : ℂ_[p]) :
    (‖(σ • a - z₀) / r‖ ≤ 1 ↔ ‖(a - z₀) / r‖ ≤ 1) ∧ (‖(a - z₀) / r‖ ≤ 1 → ‖(σ • a - z₀) / r - (a - z₀) / r‖ < 1) := by
  have e : (σ • a / z - 1) / μ = σ • ((a / z - 1) / μ) := by simp only [padicAbsGalois_smul_def, map_div₀, map_sub, map_one] at *; rw [fz, fμ]
  have s := norm_sub_div_le_one_iff_rescaled z0 u v a
  have s' := norm_sub_div_le_one_iff_rescaled z0 u v (σ • a)
  rw [e, norm_padicAbsGalois_smul] at s'
  have i := s'.1.trans s.1.symm
  exact ⟨i, fun k => (congrArg norm (by ring)).trans_lt (ultrametric_norm_sub_lt₂ (ultrametric_norm_add_lt₃ (norm_smul_sub_lt_one_of_mem_padicInertiaSubgroup h (s.1.1 k)) (s.2 k)) (s'.2 (i.2 k)))⟩
theorem norm_pow_mul_div_sub_quadratic_term_lt (hp : p ≠ 2) (h : Bd φ ρ) (n : ‖z‖ ≤ ρ) (s : IsSimpleZeroOfDlogForm c φ z) (w : ω ^ 2 = ser (th (th φ)) z) (l1 : ‖μ‖ ≤ (p : ℝ)⁻¹) (l2 : p * ‖μ‖ < ‖ω‖ ^ 2) (k : 2 * κ = (μ * ω) ^ 2) (e1 : ε < ‖κ‖)
    (e2 : ‖N - zC p c‖ * (p : ℝ)⁻¹ ≤ ε) (u : ‖z₀ / z - 1‖ ≤ ε) (f₀ : ‖F₀ - exp (ser φ z₀)‖ ≤ ε) : ε < ‖μ‖ ∧ ‖z₀ ^ N * F₀ / (z ^ N * exp (ser φ z)) - 1‖ ≤ ε ∧
    ∀ r a F, ‖r / (z * μ) - 1‖ < 1 → ‖(a - z₀) / r‖ ≤ 1 → ‖F - exp (ser φ a)‖ ≤ ε → ‖a ^ N * F / (z₀ ^ N * F₀) - 1 - κ * ((a - z₀) / r) ^ 2‖ < ‖κ‖ := by
  have p1 := one_lt_prime_real₃ (p := p)
  have q := inv_prime_lt_one_real (p := p)
  have r0 := (norm_nonneg z).trans n
  have e0 := (norm_nonneg _).trans u
  have w1 := (norm_ser_le_of_Bd (Bd_th (Bd_th h r0) r0) n).trans q.le
  have nk : ‖κ‖ = ‖μ‖ ^ 2 * ‖ω‖ ^ 2 := by rw [← mul_pow, ← norm_mul, ← norm_pow, ← k, norm_mul, norm_two_eq_one_of_ne_two hp, one_mul]
  have m1 := l1.trans q.le
  have k1 : ‖κ‖ ≤ ‖μ‖ := nk.trans_le ((mul_le_of_le_one_right (by positivity) (by rwa [← norm_pow, w])).trans (pow_le_of_le_one (norm_nonneg _) m1 two_ne_zero))
  have em := e1.trans_le k1
  have m0 := e0.trans_lt em
  have ep := em.le.trans l1
  have e3 := ep.trans q.le
  have q0 : ‖z₀ ^ N * F₀ / (z ^ N * exp (ser φ z)) - 1‖ ≤ ε := by
    have := norm_ratio_sub_one_sub_quadratic_term_le hp h n s u ep ((mul_le_mul_of_nonneg_left ep (norm_nonneg _)).trans e2) (by
      rw [← one_div, le_div_iff₀' (by positivity)] at ep
      rw [pow_succ' ε, ← mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) ep).trans (pow_le_of_le_one e0 e3 two_ne_zero)) le_rfl f₀
    refine (congrArg norm (sub_add_cancel _ _).symm).trans_le (norm_add_le_of_norm_le_ultrametric₂ this ?_)
    rw [norm_div, norm_two_eq_one_of_ne_two hp, div_one, sq]
    exact (norm_mul_le_of_norm_le_one w1).trans ((norm_mul_le_of_norm_le_one (u.trans e3)).trans u)
  refine ⟨em, q0, fun r a F v S f => ?_⟩
  obtain ⟨i, j⟩ := norm_sub_div_le_one_iff_rescaled s.1 (u.trans_lt em) v a
  have T := i.1 S
  have B : max ε (p * ‖μ‖ ^ 3) < ‖κ‖ := max_lt e1 (by rw [nk, pow_succ' _ 2, ← mul_assoc, mul_comm]; exact mul_lt_mul_of_pos_left l2 (by positivity))
  have q1 := (norm_ratio_sub_one_sub_quadratic_term_le hp h n s (a := a) (δ := ‖μ‖) (by rwa [norm_div, div_le_one m0] at T) l1 (((mul_le_mul_of_nonneg_left l1 (norm_nonneg _)).trans e2).trans (le_max_left _ _)) (le_max_right _ _) (B.le.trans k1) (f.trans (le_max_left _ _))).trans_lt B
  have E0 : z ^ N * exp (ser φ z) ≠ 0 := mul_ne_zero (pow_ne_zero _ s.1) (norm_ne_zero_iff.1 ((norm_exp_eq_one_of_norm_le_inv_p hp (norm_ser_le_of_Bd h n)).trans_ne one_ne_zero))
  rw [show ser (th (th φ)) z * (a / z - 1) ^ 2 / 2 = κ * ((a / z - 1) / μ) ^ 2 by
    rw [← w, div_pow _ μ, eq_div_of_mul_eq two_ne_zero ((mul_comm _ _).trans k)]; field_simp [norm_pos_iff.1 m0]] at q1
  rw [← div_div_div_cancel_right₀ E0 (a ^ N * F)]
  generalize z₀ ^ N * F₀ / (z ^ N * exp (ser φ z)) = Q₀ at q0
  generalize a ^ N * F / (z ^ N * exp (ser φ z)) = Q at q1
  have Q1 : ‖Q₀‖ = 1 := norm_eq_one_of_norm_sub_one_lt₂ (q0.trans_lt (ep.trans_lt q))
  have j := j S
  generalize (a - z₀) / r = x at S j
  generalize (a / z - 1) / μ = y at T j q1
  have A : ‖κ * ((y + x) * (y - x))‖ < ‖κ‖ := (norm_mul _ _).trans_lt (mul_lt_of_lt_one_right (e0.trans_lt e1) ((norm_mul_le_of_norm_le_one (norm_add_le_of_norm_le_ultrametric₂ T S)).trans_lt j))
  have := ultrametric_norm_add_lt₃ (ultrametric_norm_sub_lt₂ q1 ((norm_mul_le_of_norm_le_one (x := 1 + x * (x * κ)) (norm_add_le_of_norm_le_ultrametric₂ norm_one.le ((norm_mul_le_of_norm_le_one S).trans ((norm_mul_le_of_norm_le_one S).trans (k1.trans m1))))).trans_lt (q0.trans_lt e1))) A
  rw [← one_mul ‖Q / Q₀ - 1 - _‖, ← Q1, ← norm_mul, mul_sub, mul_sub, mul_div_cancel₀ _ (norm_ne_zero_iff.1 (Q1.trans_ne one_ne_zero))]
  exact (congrArg norm (by ring)).trans_lt this
theorem norm_smul_div_zeta_pow_sub_one_le_inv_p (hp : p ≠ 2) {ζ : ℕ → Qb p} (zs : IsCompatibleRootsOfUnity₃ p ζ) {M : ℕ} {y E : ℂ_[p]} {a a' : ℤ_[p]} (k : HasKummerExponent ζ σ z a) (k' : HasKummerExponent ζ σ E a') (h : ‖y ^ p ^ M / (z ^ N * E) - 1‖ ≤ (p : ℝ)⁻¹ ^ (M + 1)) :
    ‖σ • y / ((ζ M : ℂ_[p]) ^ ((toZModPow M a).val * N + (toZModPow M a').val) * y) - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨l, nl, el⟩ := (ex_holds₂ p ℂ_[p] hp norm_one.le).2 _ (h.trans (pow_le_of_le_one (by positivity) inv_prime_lt_one_real.le M.succ_ne_zero))
  have c : ‖l / (p ^ M : ℕ)‖ ≤ (p : ℝ)⁻¹ := by
    rwa [norm_div, Nat.cast_pow, norm_pow, padicComplex_norm_prime₄, div_le_iff₀' (pow_pos (inv_pos.2 (one_pos.trans one_lt_prime_real₃)) _), ← pow_succ, ← exp_norm ex_holds₂ hp norm_one.le nl, el]
  have e := padicComplex_exp_pow_eq_exp_nsmul hp c (p ^ M)
  have x1 := (exp_norm ex_holds₂ hp norm_one.le c).trans_le c
  have x0 := norm_ne_zero_iff.1 ((norm_exp_eq_one_of_norm_le_inv_p hp c).trans_ne one_ne_zero)
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne _)), el] at e
  generalize exp (l / (p ^ M : ℕ)) = ξ at e x1 x0
  obtain ⟨θ, q⟩ := padicComplex_exists_pow_pow_eq (r := p) z M
  have θ0 := ne_zero_of_pow_pow_eq_of_ne_zero k.1 q
  obtain ⟨v, rfl⟩ : ∃ v, y = θ ^ N * v * ξ := ⟨y / (θ ^ N * ξ), by field_simp⟩
  have q' : v ^ p ^ M = E := by
    rw [mul_pow, mul_pow, pow_right_comm, q, eq_div_iff (mul_ne_zero (pow_ne_zero _ k.1) k'.1), mul_comm] at e
    exact (mul_left_cancel₀ (pow_ne_zero _ k.1) (mul_right_cancel₀ (pow_ne_zero _ x0) e)).symm
  have v0 := ne_zero_of_pow_pow_eq_of_ne_zero k'.1 q'
  have z0 := (isPrimitiveRoot_of_Zs zs M).ne_zero (NeZero.ne _)
  have s1 : ‖σ • ξ - 1‖ ≤ (p : ℝ)⁻¹ := by rwa [← norm_padicAbsGalois_smul σ, padicAbsGalois_smul_def, map_sub, map_one] at x1
  refine (congrArg norm ?_).trans_le ((norm_div_sub_one_le_max (x1.trans_lt inv_prime_lt_one_real)).trans (max_le s1 x1))
  rw [padicComplex_galois_smul_mul₂, padicComplex_galois_smul_mul₂, padicComplex_galois_smul_pow, k.2 M θ q, k'.2 M v q', pow_add, pow_mul, mul_pow]
  field_simp
theorem norm_inertia_smul_div_eta_pow_sub_one_lt_one {l : ℕ} [Fact l.Prime] {η : ℕ → Qb p} (zs : IsCompatibleRootsOfUnity₃ l η) {M : ℕ} {y : ℂ_[p]} {a : ℤ_[l]} (i : σ ∈ padicInertiaSubgroup p) (k : HasKummerExponent η σ z a) (h : ‖y ^ l ^ M‖ = ‖z ^ N‖) :
    ‖σ • y / ((η M : ℂ_[p]) ^ ((toZModPow M a).val * N) * y) - 1‖ < 1 := by
  obtain ⟨θ, q⟩ := padicComplex_exists_pow_pow_eq (r := l) z M
  have θ0 := ne_zero_of_pow_pow_eq_of_ne_zero k.1 q
  obtain ⟨v, rfl⟩ : ∃ v, y = θ ^ N * v := ⟨y / θ ^ N, by field_simp⟩
  rw [mul_pow, pow_right_comm, q, norm_mul, mul_eq_left₀ (norm_ne_zero_iff.2 (pow_ne_zero _ k.1)), norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)] at h
  have v0 := norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have z0 := (isPrimitiveRoot_of_Zs zs M).ne_zero (NeZero.ne _)
  have := norm_smul_sub_lt_one_of_mem_padicInertiaSubgroup i h.le
  rw [← div_one ‖_‖, ← h, ← norm_div, h] at this
  refine (congrArg norm ?_).trans_lt this
  rw [padicComplex_galois_smul_mul₂, padicComplex_galois_smul_pow, k.2 M θ q, pow_mul, mul_pow]
  field_simp
theorem pow_dvd_iff_toZModPow_eq_zero₂ {x : ℤ_[p]} {m : ℕ} : (p : ℤ_[p]) ^ m ∣ x ↔ toZModPow m x = 0 := by rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker]
theorem p_smul_eq_zero_iff_toZModPow_eq_zero {l k m : ℕ} [Fact l.Prime] (ne : l ≠ p) {x : ℤ_[p]} {y : ℤ_[l]} {c : ZMod (l ^ k * p ^ m * p)} (h : ∀ a : ℤ, c = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ x - a ∧ (l : ℤ_[l]) ^ k ∣ y - a) :
    (p • c = 0 ↔ toZModPow k y = 0 ∧ toZModPow m x = 0) ∧ (p • c = 0 → (c = 0 ↔ toZModPow (m + 1) x = 0)) := by
  have a : p • c = 0 ↔ toZModPow k y = 0 ∧ toZModPow m x = 0 := by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c
    obtain ⟨d, d'⟩ := (h a).1 rfl
    rw [← pow_dvd_iff_toZModPow_eq_zero₂, ← pow_dvd_iff_toZModPow_eq_zero₂, dvd_iff_dvd_of_dvd_sub d', dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ m.le_succ).trans d), pow_p_dvd_int_iff, pow_p_dvd_int_iff, nsmul_eq_mul', ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul, mul_dvd_mul_iff_right (NeZero.ne _), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    exact ⟨fun e => ⟨dvd_of_mul_right_dvd e, dvd_of_mul_left_dvd e⟩, fun e => (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Fact.out Fact.out).2 ne)).pow.mul_dvd e.1 e.2⟩
  exact ⟨a, fun e => by simpa [pow_dvd_iff_toZModPow_eq_zero₂, (a.1 e).1] using h 0⟩
variable {X : ClosedCurveField p} {t b : X.Ω} {V : X.ValuationRings} {R : Qb p} {A : CurveWithCusps X}
theorem exists_radical_transport_factor (hp : p ≠ 2) (h : A.IsDiscSheet₂ t V R b) {y τ F : X.Ω} {k : ℕ} (N0 : N ≠ 0) (e : y ^ N = t ^ k * F) (e' : τ ^ N = t) (o : X.ev V F = 1) {ν : X.Au → Qb p} (hy : ∀ s ∈ A.J, s y = X.c (ν s) * y)
    {g : X.Au} (gτ : g τ = τ) (gV : g • V = V) (n : ∀ s, g * s * g⁻¹ ∈ A.J ↔ s ∈ A.J) (f : ∀ μ, μ ^ N = 1 → X.res g μ = μ) (fν : ∀ s ∈ A.J, X.res g (ν (g⁻¹ * s * g)) = ν s)
    (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V R b, F ∈ W ∧ X.ev W F ≠ 0 ∧ ∀ q, q = X.res g (X.ev W F) / X.ev (g • W) F → ‖q - 1‖ * p ≤ ‖(N : Qb p)‖ ∨ ¬ p ∣ N ∧ ‖q - 1‖ < 1) :
    ∀ s ∈ A.J, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V R b, ∃ δ, (‖δ - 1‖ * p ≤ 1 ∨ ¬ p ∣ N ∧ ‖δ - 1‖ < 1) ∧ ν s * δ * X.ev ((s * g) • W) y = X.res g (X.ev W y) := by
  have t0 : t ≠ 0 := fun z => h.1 (z ▸ isAlgebraic_zero)
  have v := h.2.2.2.1.2.1
  have gt : g t = t := by rw [← e', map_pow, gτ]
  have le := l1_le h.2.1
  obtain ⟨e1, e2⟩ := ev_radical_ratio_eq_one N0 t0 v.1.1 e e' (m V v).1 o gτ gV f
  have y0 : y ≠ 0 := fun z => by simp [z, place_ev_zero v.1.1] at e1
  have gy s (j : s ∈ A.J) : s (g y) = X.c (ν s) * g y := by
    have := congrArg g (hy (g⁻¹ * s * g) ((n _).1 (by simpa [mul_assoc])))
    rwa [map_mul, ← c_res_eq_apply_c, fν s j, ← AlgEquiv.mul_apply, mul_assoc, mul_inv_cancel_left, AlgEquiv.mul_apply] at this
  have fj s (j : s ∈ A.J) : s (g y / y) = g y / y := by rw [map_div₀, gy s j, hy s j, mul_div_mul_left _ _ (left_ne_zero_of_mul (hy s j ▸ (map_ne_zero s).2 y0))]
  have k1 W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V R b) : g y / y ∈ W ∧ (‖X.ev W (g y / y) ^ N - 1‖ * p ≤ ‖(N : Qb p)‖ ∨ ¬ p ∣ N ∧ ‖X.ev W (g y / y) ^ N - 1‖ < 1) := by
    obtain ⟨W, rfl⟩ := MulAction.surjective g W
    have w' := (mul_smul_mem_Sp_iff hp h (one_mem _) gt gV n).1 ((one_mul g).symm ▸ w)
    have d := div_mem_and_ev_div w.1.1 (apply_mem_smul_valuationSubring_iff.2 (m W w').1) (m _ w).1 (m _ w).2.1
    have a := mem_place_of_pow_mem N0 (e2 ▸ d.1)
    exact ⟨a, (m W w').2.2 _ (by rw [← place_ev_pow w.1.1 a, e2, d.2, ev_smul_apply_eq_res_ev w'.1.1 g (m W w').1])⟩
  obtain ⟨-, b', h', i⟩ := root_splits_covering_sheet hp h.1 le (l1_cs A).2 h.2.2.2.1 N0 (fun s j => by rw [map_pow, fj s j]) e1 k1
  rw [inf_eq_left.2 fun s j => mem_Fx_singleton_iff.2 (fj s j)] at h'
  intro s j W w
  have w' := (mul_smul_mem_Sp_iff hp h j gt gV n).2 w
  have ym W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V R b) : y ∈ W := mem_place_of_pow_mem N0 (e ▸ mul_mem (pow_mem w.1.2.1 _) (m W w).1)
  refine ⟨_, ((i _).1 (s0_sub hp h.1 h.2.2.2.1 h' w')).2, ?_⟩
  have := ev_smul_apply_eq_res_ev w.1.1 (s * g) (ym W w)
  rw [map_mul, res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 j), one_mul, AlgEquiv.mul_apply, gy s j, ← div_mul_cancel₀ (g y) y0, place_ev_c_mul w'.1.1 _ (mul_mem (k1 _ w').1 (ym _ w')), place_ev_mul w'.1.1 (k1 _ w').1 (ym _ w')] at this
  rw [mul_assoc, this]
end ProPGrothendieck.CurvesOverTowers
