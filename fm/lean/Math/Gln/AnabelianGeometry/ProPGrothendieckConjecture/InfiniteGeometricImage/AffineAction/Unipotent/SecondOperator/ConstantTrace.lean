import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.Bracket

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F
open scoped Classical
variable {k : Type} [Field k] {α β c : k} {f g : PolynomialPowerSeries k⟦X⟧}
theorem weight_eq_of_euler_eigenvector_coeff_ne_zero [CharZero k] (e : D0 α β f = c • f) {i m j : ℕ} (n : cf i m j f ≠ 0) : i * α + j * β = c ∧ m = 0 := by
  have E : ∀ m : ℕ, (i * α + j * β - c) * cf i m j f + (m + 1) * cf i (m + 1) j f = 0 := fun m => by
    have := congrArg (cf i m j) e
    rw [cf_D0_eq_weight_mul_add, polynomialPowerSeries_coeff_smul] at this
    linear_combination this
  by_cases o : i * α + j * β = c
  · refine ⟨o, ?_⟩
    cases m with
    | zero => rfl
    | succ m =>
      have := E m
      rw [o, sub_self, zero_mul, zero_add] at this
      exact absurd ((mul_eq_zero.1 this).resolve_left (Nat.cast_add_one_ne_zero m)) n
  · obtain ⟨d, hd⟩ := exists_bound_cf_eq_zero f (j + 1)
    refine absurd (Nat.decreasingInduction' (P := fun m => cf i m j f = 0) (n := m + d) (fun m _ _ z => ?_) le_self_add (hd _ le_add_self i j j.lt_succ_self)) n
    have := E m
    rw [z, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 o)
theorem coeff_const_mul_X (a : k) (i n j : ℕ) : cf i n j (C (Polynomial.C (C a * X)) : PolynomialPowerSeries k⟦X⟧) = if i = 1 ∧ n = 0 ∧ j = 0 then a else 0 := by
  rw [cf, coeff_C]
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, rfl, -⟩ := h2; simp
  · rw [Polynomial.coeff_C]
    split_ifs with h3
    · rw [coeff_C_mul, coeff_X, if_neg fun h4 => h2 ⟨h4, h3, h1⟩, mul_zero]
    · simp
  · exact absurd h2.2.2 h1
  · simp
theorem fs_k1 [CharZero k] {κ : k} (k0 : κ ≠ 0) (e : D0 κ (2 * κ) f = κ • f) : f = C (Polynomial.C (C (cf 1 0 0 f) * X)) := polynomialPowerSeries_coeff_ext fun i n j => by
  rw [coeff_const_mul_X]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · by_contra o
    obtain ⟨a, rfl⟩ := weight_eq_of_euler_eigenvector_coeff_ne_zero e o
    have : ((i + 2 * j : ℕ) : k) = (1 : ℕ) := by push_cast; exact mul_right_cancel₀ k0 (by linear_combination a)
    have := Nat.cast_injective this
    exact h ⟨by omega, rfl, by omega⟩
theorem exists_eq_variable_mul_of_coeff_zero (h : ∀ n j, cf 0 n j f = 0) : ∃ f', f = ww k * f' := by
  refine ⟨mk fun j => (coeff j f).sum fun n a => .monomial n (mk fun i => coeff (i + 1) a), polynomialPowerSeries_coeff_ext fun i n j => ?_⟩
  simp only [cf, coeff_C_mul, Polynomial.coeff_C_mul, coeff_mk]
  rw [coeff_sum_monomial_apply _ (by ext; simp)]
  cases i with
  | zero => simpa [cf] using h n j
  | succ i => rw [coeff_succ_X_mul, coeff_mk]
def fs_e (l : k) : PolynomialPowerSeries k⟦X⟧ →+* PolynomialPowerSeries k⟦X⟧ := io.comp (PowerSeries.map (Polynomial.evalRingHom (C l)))
theorem coeff_eval_polynomial_variable (l : k) (i n j : ℕ) : cf i n j (fs_e l f) = if n = 0 then (coeff j f).sum fun m a => coeff i a * l ^ m else 0 := by
  rw [fs_e, RingHom.comp_apply, cf_io_eq_ite, coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum, map_sum]
  exact if_congr Iff.rfl (Finset.sum_congr rfl fun m _ => by rw [← map_pow, mul_comm, coeff_C_mul, mul_comm]) rfl
theorem order_eval_polynomial_variable {N : ℕ} (l : k) (h : HasOrderAtLeast N f) : HasOrderAtLeast N (fs_e l f) := fun i n j o => by
  rw [coeff_eval_polynomial_variable]
  split_ifs
  · exact Finset.sum_eq_zero fun m _ => by show cf i m j f * l ^ m = 0; rw [h i m j o, zero_mul]
  · rfl
theorem fs_e0 [Infinite k] (h : ∀ l, fs_e l f = 0) : f = 0 := polynomialPowerSeries_coeff_ext fun i n j => by
  have e : ((coeff j f).sum fun m a => Polynomial.monomial m (coeff i a)) = 0 := Polynomial.funext fun l => by
    have := congrArg (cf i 0 j) (h l)
    rw [coeff_eval_polynomial_variable, if_pos rfl, polynomialPowerSeries_coeff_zero] at this
    rw [Polynomial.eval_zero, ← this, Polynomial.sum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun m _ => Polynomial.eval_monomial ..
  have := congrArg (Polynomial.coeff · n) e
  simp only [Polynomial.coeff_sum, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
  rw [Polynomial.sum, Finset.sum_ite_eq'] at this
  rw [polynomialPowerSeries_coeff_zero]
  by_cases o : n ∈ (coeff j f).support
  · rwa [if_pos o] at this
  · rw [cf, Polynomial.notMem_support_iff.1 o, map_zero]
theorem fs_w {R I J : Type} [CommRing R] [Fintype I] (𝔞 : Ideal R) (M : Matrix J I R) {u v : I → R} (h : ∀ a b, u a * v b - u b * v a ∈ 𝔞) (a b : J) : (M *ᵥ u) a * (M *ᵥ v) b - (M *ᵥ u) b * (M *ᵥ v) a ∈ 𝔞 := by
  rw [mul_comm _ ((M *ᵥ v) a)]
  simp only [mulVec, dotProduct, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  exact sum_mem fun c _ => sum_mem fun e _ => by convert 𝔞.mul_mem_left (M a c * M b e) (h c e) using 1; ring
def fs_c0 : PolynomialPowerSeries k⟦X⟧ →+* k := (constantCoeff (R := k)).comp (Polynomial.constantCoeff.comp constantCoeff)
theorem constant_term_eq_coeff_zero : fs_c0 f = cf 0 0 0 f := by simp [fs_c0, cf, Polynomial.coeff_zero_eq_eval_zero]
theorem isUnit_map_eval_of_constant_term_eq_one {I : Type} [Fintype I] (l : k) (P : Matrix I I (PolynomialPowerSeries k⟦X⟧)) (h : ∀ a b, cf 0 0 0 (fs_e l (P a b)) = if a = b then 1 else 0) : IsUnit (P.map (fs_e l)) := by
  rw [Matrix.isUnit_iff_isUnit_det, show P.map (fs_e l) = (fs_e l).mapMatrix P from rfl, ← RingHom.map_det]
  refine isUnit_of_cf_ne_zero_of_cf_succ_eq_zero ?_ fun i m => by rw [coeff_eval_polynomial_variable, if_neg (Nat.succ_ne_zero m)]
  rw [← constant_term_eq_coeff_zero, RingHom.map_det, RingHom.map_det, show fs_c0.mapMatrix ((fs_e l).mapMatrix P) = 1 from Matrix.ext fun a b => (constant_term_eq_coeff_zero.trans (h a b)).trans (Matrix.one_apply).symm, det_one]
  exact one_ne_zero
theorem fs_tr {r : ℕ} (κ : k) (ν : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) : (Tm α β κ ν ν B).trace = D0 α β B.trace - κ • B.trace := by
  simp only [Matrix.trace, Matrix.diag, Tm_apply₂, ← a0_eq_D0, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [sub_self, zero_sub, neg_smul, sub_eq_add_neg]
end ProPGrothendieck.SO.A.U
