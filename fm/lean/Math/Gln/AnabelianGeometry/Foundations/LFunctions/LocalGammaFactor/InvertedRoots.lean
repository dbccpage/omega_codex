import Gln.AnabelianGeometry.Foundations.LFunctions.LocalGammaFactor.PowerSeriesSums
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterTwists.Part02
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CoefficientFunctionalEquation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
open Cv Cv.GodementJacquetCoefficient B2 ConverseTheoremTwists
variable {Om : Type} [Field Om]
def IsReciprocalRootPolynomial (p p' : Om[X]) : Prop := p'.eval 0 = 1 ∧ ∃ (c : Om) (n : ℕ), c ≠ 0 ∧ ∀ T, T ≠ 0 → p.eval T⁻¹ * T ^ n = c * p'.eval T
theorem IsReciprocalRootPolynomial.mul {p p' q q' : Om[X]} (h : IsReciprocalRootPolynomial p p') (h' : IsReciprocalRootPolynomial q q') : IsReciprocalRootPolynomial (p * q) (p' * q') := by
  obtain ⟨a, c, n, b, h⟩ := h
  obtain ⟨a', c', n', b', h'⟩ := h'
  exact ⟨by simp [a, a'], c * c', n + n', mul_ne_zero b b', fun T t => by rw [eval_mul, eval_mul, pow_add, mul_mul_mul_comm, h T t, h' T t, mul_mul_mul_comm]⟩
theorem IsReciprocalRootPolynomial.ne {p p' : Om[X]} (h : IsReciprocalRootPolynomial p p') : (p' : PowerSeries Om) ≠ 0 := fun e => by simpa [coe_eq_zero_iff.1 e] using h.1
theorem IsReciprocalRootPolynomial.uq [Infinite Om] {p p' q' : Om[X]} (h : IsReciprocalRootPolynomial p p') (h' : IsReciprocalRootPolynomial p q') : p' = q' := by
  obtain ⟨a, c, n, b, h⟩ := h
  obtain ⟨a', c', n', b', h'⟩ := h'
  exact eq_of (n := n') (n' := n) a a' b b' fun T t => by rw [← h T t, ← h' T t, mul_right_comm]
theorem isReciprocalRootPolynomial_ld_map_inv {d : ℕ} (hd : d ≠ 0) {B : Multiset Om} (h : 0 ∉ B) : IsReciprocalRootPolynomial (PowerEulerPolynomial d B) (PowerEulerPolynomial d (B.map (·⁻¹))) := ⟨powerEulerPolynomial_eval_zero hd _, by simpa using Ld_eval_inv_functional_equation d h one_ne_zero⟩
theorem exists_isReciprocalRootPolynomial_prod {I : Type} (s : Finset I) {p : I → Om[X]} (h : ∀ i ∈ s, ∃ q, IsReciprocalRootPolynomial (p i) q) : ∃ q, IsReciprocalRootPolynomial (∏ i ∈ s, p i) q :=
  Finset.prod_induction _ (fun p => ∃ q, IsReciprocalRootPolynomial p q) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) ⟨1, by simp, 1, 0, by simp⟩ h
theorem powerSeries_eq_of_reciprocal_polynomial [Infinite Om] {p p' : Om[X]} (h : IsReciprocalRootPolynomial p p') {S : PowerSeries Om} {a : ℤ} (e : ∀ j, zc (p : PowerSeries Om) j = zc S (a - j)) :
    ∃ (m m' : ℕ) (c : Om), c ≠ 0 ∧ PowerSeries.X ^ m * S = PowerSeries.C c * PowerSeries.X ^ m' * (p' : PowerSeries Om) := by
  obtain ⟨-, c, n, b, h⟩ := h
  obtain ⟨q, q', e1, rfl, e3⟩ := le_conv (Om := Om) _ S a e
  obtain rfl := coe_inj.1 e1
  refine ⟨n + (-a).toNat, a.toNat, c, b, ?_⟩
  have : X ^ (n + (-a).toNat) * q' = C c * X ^ a.toNat * p' := eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : Om)).infinite_compl.mono fun T (t : T ≠ 0) => by
    have e4 : p.eval T⁻¹ = T⁻¹ ^ a * q'.eval T⁻¹⁻¹ := e3 _ (inv_ne_zero t)
    have e5 : T ^ (-a).toNat = T⁻¹ ^ a * T ^ a.toNat := by rw [_root_.inv_zpow', ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ t]; congr 1; omega
    simp only [Set.mem_ofPred_eq, eval_mul, eval_pow, eval_X, eval_C]
    rw [mul_right_comm, ← h T t, e4, inv_inv, pow_add, e5]; ring)
  simpa using congrArg (fun p : Om[X] => (p : PowerSeries Om)) this
theorem coeff_rescale_expand (c : Om) {d : ℕ} (hd : d ≠ 0) (F : PowerSeries Om) (n : ℕ) : PowerSeries.coeff n (sg c d hd F) = if d ∣ n then c ^ (n / d) * PowerSeries.coeff (n / d) F else 0 := by
  simp [sg, PowerSeries.coeff_expand, PowerSeries.coeff_rescale]
theorem rescale_expand_localFactor (c : Om) {d : ℕ} (hd : d ≠ 0) (Y : Multiset Om) : sg c⁻¹ d hd (PowerEulerPolynomial 1 (Y.map (·⁻¹)) : PowerSeries Om) = (PowerEulerPolynomial d ((Y.map (c * ·)).map (·⁻¹)) : Om[X]) := by
  rw [sg_coe_eq_comp]; simp [PowerEulerPolynomial, multiset_prod_comp, mul_assoc]
theorem zc_ld_one_eq_lc (B : Multiset Om) (j : ℤ) : zc (PowerEulerPolynomial 1 B : PowerSeries Om) j = EulerPolynomialCoeff B j := by simp [zc, EulerPolynomialCoeff, prod_one_sub_eq_powerEulerPolynomial_one]
theorem functional_equation_against_duality [Infinite Om] {d k : ℕ} (hd : d ≠ 0) {s c w : Om} (hs : s ≠ 0) (hc : c ≠ 0) {B B' Y Y' : Multiset Om} (b : 0 ∉ B) (b' : 0 ∉ B') (y : 0 ∉ Y) (y' : 0 ∉ Y') {β β' η η' : Om[X]}
    (f : IsReciprocalRootPolynomial β η) (f' : IsReciprocalRootPolynomial β' η') (h : PowerEulerPolynomial 1 B * (PowerEulerPolynomial d (Y'.map (c * ·)) * β') = PowerEulerPolynomial 1 (B'.map (s ^ 2 / ·)) * (PowerEulerPolynomial d (Y.map (c * ·)) * β)) {δ : ℤ → Om} {i a : ℤ} {Γ F : PowerSeries Om}
    (e : ∀ e : ℤ, s ^ (k * e) * zc (PowerEulerPolynomial 1 B : PowerSeries Om) e = w * (s ^ 2) ^ ((k + 1) * e) *
      zc (PowerSeries.rescale (s ^ k) (PowerEulerPolynomial 1 B') * PowerSeries.expand d hd (PowerSeries.mk fun n => c ^ (i - n) * δ (i - n)) * Γ) (a - e))
    (hF : F * PowerEulerPolynomial 1 (Y.map (·⁻¹)) = PowerEulerPolynomial 1 (Y'.map (·⁻¹)) * PowerSeries.mk fun n => s ^ ((k + 2 : ℤ) * d * (i - n)) * δ (i - n)) :
    ∃ (m m' : ℕ) (u v : Om), v ≠ 0 ∧ PowerSeries.X ^ m * PowerSeries.C u * sg c⁻¹ d hd F * (PowerSeries.rescale (s ^ (-(k + 2 : ℤ))) Γ * (η' : PowerSeries Om)) = PowerSeries.C v * PowerSeries.X ^ m' * (η : PowerSeries Om) := by
  have f1 := isReciprocalRootPolynomial_ld_map_inv one_ne_zero (B := B'.map (s ^ 2 / ·)) (by simpa [hs] using b')
  have f2 := isReciprocalRootPolynomial_ld_map_inv hd (B := Y.map (c * ·)) (by simpa [hc] using y)
  have e1 := congrArg (fun p : Om[X] => (p : PowerSeries Om)) (((isReciprocalRootPolynomial_ld_map_inv one_ne_zero b).mul ((isReciprocalRootPolynomial_ld_map_inv hd (B := Y'.map (c * ·)) (by simpa [hc] using y')).mul f')).uq (h ▸ f1.mul (f2.mul f)))
  have e2 := congrArg (sg c⁻¹ d hd) hF
  simp only [coe_mul, map_mul, rescale_expand_localFactor] at e1 e2
  obtain ⟨m, m', v, v0, e3⟩ := powerSeries_eq_of_reciprocal_polynomial (isReciprocalRootPolynomial_ld_map_inv one_ne_zero b) (a := a) (S := PowerSeries.C (w * s ^ ((k + 2) * a)) * PowerSeries.rescale (s ^ (-(k + 2 : ℤ))) _) fun j => by
    rw [zc_C_mul_eq_mul, zc_rescale_eq_pow_mul, ← mul_right_inj' (zpow_ne_zero (k * j) hs), e, ← mul_assoc, ← mul_assoc, mul_left_comm, mul_assoc w (_ * _), ← _root_.zpow_mul, ← zpow_natCast s 2, ← _root_.zpow_mul,
      ← zpow_add₀ hs, ← zpow_add₀ hs]
    congr 3; push_cast; ring
  have e4 : PowerSeries.rescale (s ^ (-(k + 2 : ℤ))) (PowerSeries.rescale (s ^ k) (PowerEulerPolynomial 1 B' : Om[X])) = (PowerEulerPolynomial 1 ((B'.map (s ^ 2 / ·)).map (·⁻¹)) : Om[X]) := by
    rw [PowerSeries.rescale_rescale, rescale_coe_eq_comp, ← zpow_natCast, ← zpow_add₀ hs, show (k : ℤ) + -(k + 2) = -2 by ring]
    simp [PowerEulerPolynomial, multiset_prod_comp, mul_assoc, div_eq_mul_inv, zpow_ofNat]
  have e5 : PowerSeries.rescale (s ^ (-(k + 2 : ℤ))) (PowerSeries.expand d hd (PowerSeries.mk fun n => c ^ (i - n) * δ (i - n))) =
      PowerSeries.C (c ^ i * s ^ (-((k + 2 : ℤ) * d * i))) * sg c⁻¹ d hd (PowerSeries.mk fun n => s ^ ((k + 2 : ℤ) * d * (i - n)) * δ (i - n)) := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, coeff_rescale_expand, PowerSeries.coeff_expand]
    split_ifs with t
    · obtain ⟨n, rfl⟩ := t
      have : (s ^ (-(k + 2 : ℤ))) ^ (d * n) = s ^ (-((k + 2 : ℤ) * d * i)) * s ^ ((k + 2 : ℤ) * d * (i - n)) := by
        rw [← zpow_add₀ hs, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring
      simp only [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), PowerSeries.coeff_mk, this, zpow_sub₀ hc, zpow_natCast, inv_pow]
      ring
    · simp
  rw [map_mul (PowerSeries.rescale _), map_mul (PowerSeries.rescale _), e4, e5] at e3
  refine ⟨m, m', w * s ^ ((k + 2) * a) * (c ^ i * s ^ (-((k + 2 : ℤ) * d * i))), v, v0, mul_left_cancel₀ (mul_ne_zero f1.ne f2.ne) ?_⟩
  rw [map_mul]
  generalize PowerSeries.C (w * s ^ ((k + 2) * a)) = A₁, PowerSeries.C (c ^ i * s ^ (-((k + 2 : ℤ) * d * i))) = A₂, PowerSeries.rescale (s ^ (-(k + 2 : ℤ))) Γ = Γ,
    ((PowerEulerPolynomial 1 ((B'.map (s ^ 2 / ·)).map (·⁻¹)) : Om[X]) : PowerSeries Om) = U, ((PowerEulerPolynomial d ((Y'.map (c * ·)).map (·⁻¹)) : Om[X]) : PowerSeries Om) = Z at *
  linear_combination (U * PowerSeries.X ^ m * A₁ * A₂ * Γ * (η' : PowerSeries Om)) * e2 + (Z * (η' : PowerSeries Om)) * e3 + (PowerSeries.C v * PowerSeries.X ^ m') * e1
theorem mul_pow_eq_of_rescale_expand_eq {d : ℕ} (hd : d ≠ 0) {c c' u u' : Om} (hc : c ≠ 0) (hc' : c' ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0) {F : PowerSeries Om} {p p' : ℕ}
    (h : PowerSeries.X ^ p * (PowerSeries.C u * sg c d hd F) = PowerSeries.X ^ p' * (PowerSeries.C u' * sg c' d hd F)) (n : ℕ) (hn : PowerSeries.coeff n F ≠ 0) : u * c ^ n = u' * c' ^ n := by
  wlog l : p ≤ p' generalizing c c' u u' p p'
  · exact (this hc' hc hu' hu h.symm (by omega)).symm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, mul_assoc, mul_right_inj' (pow_ne_zero _ PowerSeries.X_ne_zero)] at h
  have d0 := Nat.pos_of_ne_zero hd
  have e := fun n => congrArg (PowerSeries.coeff (d * n)) h
  simp only [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul, coeff_rescale_expand, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ d0] at e
  rcases t with _ | t
  · exact mul_right_cancel₀ hn (by simpa [Nat.mul_div_cancel_left _ d0, mul_assoc, -mul_eq_mul_left_iff] using e n)
  have ex : ∃ n, PowerSeries.coeff n F ≠ 0 := ⟨n, hn⟩
  refine (mul_ne_zero hu (mul_ne_zero (pow_ne_zero _ hc) (Nat.find_spec ex)) ((e _).trans ?_)).elim
  split_ifs with a b
  · rw [of_not_not (Nat.find_min ex (Nat.div_lt_of_lt_mul (by omega))), mul_zero, mul_zero]
  · exact mul_zero _
  · rfl
theorem pow_eq_const_on_coeff_support {d : ℕ} (hd : d ≠ 0) {c ζ : Om} (hc : c ≠ 0) (hζ : ζ ≠ 0) {F Δ η : PowerSeries Om} (h0 : η ≠ 0)
    (h : ∃ (m m' : ℕ) (u v : Om), v ≠ 0 ∧ PowerSeries.X ^ m * PowerSeries.C u * sg c⁻¹ d hd F * Δ = PowerSeries.C v * PowerSeries.X ^ m' * η)
    (h' : ∃ (m m' : ℕ) (u v : Om), v ≠ 0 ∧ PowerSeries.X ^ m * PowerSeries.C u * sg (c * ζ)⁻¹ d hd F * Δ = PowerSeries.C v * PowerSeries.X ^ m' * η) :
    F ≠ 0 ∧ ∃ κ, ∀ n, PowerSeries.coeff n F ≠ 0 → ζ ^ n = κ := by
  obtain ⟨m, m', u, v, a, h⟩ := h
  obtain ⟨n, n', u', v', a', h'⟩ := h'
  have z : ∀ {v : Om} m, v ≠ 0 → PowerSeries.C v * PowerSeries.X ^ m * η ≠ 0 := fun m a =>
    mul_ne_zero (mul_ne_zero (by simpa using a) (pow_ne_zero _ PowerSeries.X_ne_zero)) h0
  have b := h.trans_ne (z _ a)
  have b' := h'.trans_ne (z _ a')
  have F0 : F ≠ 0 := fun e => b (by simp [e])
  have u0 : u ≠ 0 := fun e => b (by simp [e])
  have u1 : u' ≠ 0 := fun e => b' (by simp [e])
  refine ⟨F0, u' * v / (u * v'), fun j hj => ?_⟩
  have := mul_pow_eq_of_rescale_expand_eq hd (inv_ne_zero hc) (inv_ne_zero (mul_ne_zero hc hζ)) (mul_ne_zero u0 a') (mul_ne_zero u1 a) (p := m + n') (p' := n + m')
    (mul_right_cancel₀ (right_ne_zero_of_mul b) (by
      simp only [map_mul]
      linear_combination (PowerSeries.C v' * PowerSeries.X ^ n') * h - (PowerSeries.C v * PowerSeries.X ^ m') * h')) j hj
  rw [inv_pow, inv_pow, mul_pow] at this
  field_simp at this ⊢
  linear_combination this
theorem exists_coeff_eq_mul_powerEulerPolynomial_inv_roots [Infinite Om] {B : Multiset Om} (h : 0 ∉ B) : ∃ κ, κ ≠ 0 ∧ ∀ j, EulerPolynomialCoeff B j = κ * zc (PowerEulerPolynomial 1 (B.map (·⁻¹)) : PowerSeries Om) (B.card - j) :=
  ⟨(B.map (-·)).prod, Multiset.prod_ne_zero (by simpa using h), fun j => by
    rw [coeff_functional_equation_of_value B (B.map (·⁻¹)) (B.map (-·)).prod 1 B.card fun T t => by
      rw [one_mul, mul_right_comm, ← flip h (inv_ne_zero t), inv_inv, zpow_natCast, inv_pow, inv_mul_cancel_right₀ (pow_ne_zero _ t)], zc_ld_one_eq_lc]; simp⟩
theorem localFactor_convolution_eq [Infinite Om] {Y Y' : Multiset Om} (y : 0 ∉ Y) (y' : 0 ∉ Y') {r n : ℕ} (hr : Y'.card ≤ r) {G : ℤ → Om} {i : ℤ} (hi : ∀ β, i < β → G β = 0) {c : Om} (hc : c ≠ 0)
    (h : PowerSeries.C c * PowerSeries.X ^ n * (PowerEulerPolynomial 1 (Y.map (·⁻¹)) : PowerSeries Om) = (PowerEulerPolynomial 1 (Y'.map (·⁻¹)) : PowerSeries Om) * PowerSeries.mk fun n => G (i - n)) :
    ∃ (a : ℤ) (c' : Om), c' ≠ 0 ∧ ∀ e : ℤ, ∑ j ∈ Finset.range (r + 1), EulerPolynomialCoeff Y' j * G (e - j) = c' * EulerPolynomialCoeff Y (e - a) := by
  obtain ⟨κ, a, b⟩ := exists_coeff_eq_mul_powerEulerPolynomial_inv_roots y
  obtain ⟨κ', a', b'⟩ := exists_coeff_eq_mul_powerEulerPolynomial_inv_roots y'
  refine ⟨Y'.card + i - n - Y.card, κ' * c / κ, by positivity, fun e => ?_⟩
  have := finsum_zc_mul_eq_zc_mul_expand (PowerEulerPolynomial 1 (Y'.map (·⁻¹)) : Om[X]) hi one_ne_zero (Y'.card - e)
  rw [PowerSeries.expand_one_apply, ← h, mul_assoc, zc_C_mul_eq_mul, zc_X_pow_mul] at this
  rw [b, ← mul_assoc, div_mul_cancel₀ _ a, mul_assoc, show Y.card - (e - (Y'.card + i - n - Y.card)) = Y'.card - e + i * (1 : ℕ) - n by push_cast; ring, ← this, mul_finsum,
    finsum_congr (g := fun β => EulerPolynomialCoeff Y' (e - β) * G β) fun β => by rw [b', mul_assoc]; congr 3; push_cast; ring,
    finsum_eq_sum_of_support_subset (s := (Finset.range (r + 1)).image fun j : ℕ => e - j) _ fun β t => ?_, Finset.sum_image fun _ _ _ _ e => by simpa using e]
  · simp
  have t1 := left_ne_zero_of_mul t
  have t2 := not_lt.1 (mt (Lc_neg _) t1)
  have t3 := not_lt.1 (mt (intCoeff_of_neg₂ _) (right_ne_zero_of_mul ((b' _).symm.trans_ne t1)))
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(e - β).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
