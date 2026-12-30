import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
abbrev cmf (A : Type) [CommRing A] (n : ℕ) : A[X] := (X ^ (n + 2) - X) ^ 2 - 4
abbrev auxiliaryCurvePolynomial (A : Type) [CommRing A] (n : ℕ) : A[X] := (1 - X ^ (n + 1)) ^ 2 - 4 * X ^ (2 * n + 4)
section
variable {k : Type} [Field k]
theorem iterate_derivative_comp_of_derivative_eq_one {B : k[X]} (b : derivative B = 1) (i : ℕ) (h : k[X]) : derivative^[i] (h.comp B) = (derivative^[i] h).comp B := by
  induction i generalizing h with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp, b, one_mul, ih]
theorem eq_zero_of_derivative_cmf_eq {p n : ℕ} [hp : Fact p.Prime] [CharP k p] (p2 : p ≠ 2) (hn : p = n + 2) {P Q γ : k[X]} (g : γ ≠ 0) (d : P.natDegree ≤ n)
    (e : 2 * P * γ ^ p = 2 * derivative Q * cmf k n + Q * derivative (cmf k n)) : P = 0 := by
  obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two p2
  have c0 : ((p : ℕ) : k[X]) = 0 := CharP.cast_eq_zero _ _
  have two : (2 : k[X]) ≠ 0 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff k[X] p 2).1 o))
  have e1 : derivative (Q * cmf k n ^ (m + 1)) = γ ^ p * (P * cmf k n ^ m) := mul_left_cancel₀ two (by
    have c1 := c0
    rw [hm] at c1
    push_cast at c1
    rw [derivative_mul, derivative_pow_succ, map_add, map_natCast, map_one]
    linear_combination -cmf k n ^ m * e + Q * cmf k n ^ m * derivative (cmf k n) * c1)
  have e2 : ∀ (i : ℕ) (R : k[X]), derivative^[i] (γ ^ p * R) = γ ^ p * derivative^[i] R := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => intro R; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_mul, derivative_pow, map_natCast, c0, ← ih]; simp
  have e3 : derivative^[2 * m] (P * cmf k n ^ m) = 0 := (mul_eq_zero.1 (by
    rw [← e2, ← e1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hm, iterate_derivative_eq_factorial_smul_sum, nsmul_eq_mul,
      (CharP.cast_eq_zero_iff k[X] p _).2 (Nat.dvd_factorial hp.out.pos le_rfl), zero_mul])).resolve_left (pow_ne_zero p g)
  have i1 : (cmf k n).comp (X + 1) = cmf k n := by simp [← hn, add_pow_char]
  clear e e1
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P with | _ _ ih
  subst hd
  by_contra P0
  have t : P.comp (X + 1) = taylor 1 P := by rw [taylor_apply, C_1]
  have e4 : P.comp (X + 1) - P = 0 := by
    by_contra o
    have := natDegree_lt_natDegree o (degree_sub_lt_left (by rw [t, degree_taylor]) (by simpa [t] using P0) (by rw [t, leadingCoeff_taylor]))
    rw [show (P.comp (X + 1)).natDegree = P.natDegree by rw [t, natDegree_taylor]] at this
    refine o (ih _ this (by omega) ?_ rfl)
    have := congrArg (comp · (X + 1)) e3
    simp only [← iterate_derivative_comp_of_derivative_eq_one (B := X + 1) (by simp), mul_comp, pow_comp, i1, zero_comp] at this
    rw [sub_mul, iterate_derivative_sub, this, e3, sub_zero]
  have e5 : ∀ i : ℕ, P.eval (i : k) = P.eval 0 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [← ih, ← sub_eq_zero]; simpa [eval_comp] using congrArg (eval (i : k)) e4
  have e6 : P - C (P.eval 0) = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin p => (i : k))
    (fun i j h => Fin.ext (CharP.natCast_injOn_Iio k p i.2 j.2 h)) (by simp [e5]) (by rw [natDegree_sub_C, Fintype.card_fin]; omega)
  have mo : Monic ((X ^ 2 - C 4 : k[X]) ^ m) := (monic_X_pow_sub_C _ two_ne_zero).pow m
  rw [sub_eq_zero.1 e6, iterate_derivative_C_mul, show cmf k n ^ m = ((X ^ 2 - C 4 : k[X]) ^ m).comp (X - X ^ p) by simp [cmf, ← hn, map_ofNat]; ring,
    iterate_derivative_comp_of_derivative_eq_one (by simp [derivative_X_pow]), ← sub_eq_zero.1 e6] at e3
  have := congrArg (eval 0) ((mul_eq_zero.1 e3).resolve_left P0)
  rw [eval_comp, show eval 0 (X - X ^ p : k[X]) = 0 by simp [hp.out.ne_zero], ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    show ((X ^ 2 - C 4 : k[X]) ^ m).coeff (2 * m) = 1 by rw [← mo.coeff_natDegree, natDegree_pow, natDegree_X_pow_sub_C, mul_comm], eval_zero, nsmul_one, CharP.cast_eq_zero_iff k p, hp.out.dvd_factorial] at this
  omega
theorem cm_sep [IsAlgClosed k] (n : ℕ) (two : (2 : k) ≠ 0) (h : ∀ a : k, (n + 2) * a ^ (n + 1) = 1 → (a ^ (n + 2) - a) ^ 2 ≠ 4) :
    ((cmf k n).Separable ∧ ¬ IsUnit (cmf k n)) ∧ (auxiliaryCurvePolynomial k n).Separable ∧ ¬ IsUnit (auxiliaryCurvePolynomial k n) := by
  have four : (4 : k) ≠ 0 := fun o => pow_ne_zero 2 two (by rw [← o]; norm_num)
  have u : ∀ f : k[X], IsUnit f → ∀ a, f.eval a ≠ 0 := fun f u a => (u.map (evalRingHom a)).ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ (n + 2) - X - 2 : k[X]) (fun o => by
    simpa [coeff_X, coeff_C] using congrArg (coeff · (n + 2)) (eq_C_of_degree_eq_zero o))
  have hz : z ^ (n + 2) - z = 2 := by simpa [sub_eq_zero] using hz
  have z0 : z ≠ 0 := fun o => two (by simp [← hz, o])
  refine ⟨⟨(isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun a => by_contra fun o => ?_, fun o => u _ o z ?_⟩,
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun a => by_contra fun o => ?_, fun o => u _ o z⁻¹ ?_⟩
  · simp only [not_or, not_not, derivative_sq, derivative_X_pow_succ, derivative_ofNat, derivative_X, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_ofNat, map_one, map_zero, Algebra.algebraMap_self, RingHom.id_apply] at o
    have a0 : a ^ (n + 2) - a ≠ 0 := fun e => four (by rw [e] at o; linear_combination -o.1)
    exact h a (mul_left_cancel₀ (mul_ne_zero two a0) (by push_cast at o; linear_combination o.2)) (by linear_combination o.1)
  · simp only [eval_sub, eval_pow, eval_X, hz, eval_ofNat]; norm_num
  · simp only [not_or, not_not, derivative_mul, derivative_sq, derivative_X_pow_succ, derivative_ofNat, derivative_one, map_sub, map_add, map_pow, map_mul, aeval_X, aeval_C, map_ofNat, map_one, map_zero, Algebra.algebraMap_self, RingHom.id_apply] at o
    have a0 : a ≠ 0 := fun e => by simp [e] at o
    have a1 : 1 - a ^ (n + 1) ≠ 0 := fun e => mul_ne_zero four (pow_ne_zero (2 * n + 4) a0) (by rw [e] at o; linear_combination -o.1)
    have a2 : a ^ (n + 1) = n + 2 := mul_left_cancel₀ (mul_ne_zero two a1) (by push_cast at o; linear_combination a * o.2 - (2 * n + 4) * o.1)
    have a3 : ∀ j, a⁻¹ ^ j * a ^ j = 1 := fun j => by rw [← mul_pow, inv_mul_cancel₀ a0, one_pow]
    refine h a⁻¹ (by rw [← a2, mul_comm, a3]) ?_
    rw [show a⁻¹ ^ (n + 2) - a⁻¹ = a⁻¹ ^ (n + 2) * (1 - a ^ (n + 1)) by rw [mul_sub, mul_one, pow_succ' _ (n + 1), mul_assoc, a3, mul_one], mul_pow, sub_eq_zero.1 o.1]
    linear_combination 4 * a3 (2 * n + 4)
  · simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_one, eval_ofNat]
    have : z⁻¹ ^ (n + 2) * z ^ (n + 2) = 1 := by rw [← mul_pow, inv_mul_cancel₀ z0, one_pow]
    rw [show 1 - z⁻¹ ^ (n + 1) = z⁻¹ ^ (n + 2) * 2 by rw [← hz, mul_sub, this, pow_succ _ (n + 1), inv_mul_cancel_right₀ z0]]; ring
theorem cm_exp {p : ℕ} [hp : Fact p.Prime] [CharP k p] (N : Subfield k) {y : k} (hy : y ∈ N) : ∃ M : Subfield k, y ∈ M ∧ (∀ b ∈ N, b ^ p ∈ M) ∧ ∀ a ∈ M, ∃ b : Fin p → N, a = ∑ i, y ^ i.1 * (b i).1 ^ p := by
  let P := N.map (frobenius k p)
  let q : P[X] := X ^ p - C ⟨y ^ p, y, hy, rfl⟩
  have mo : q.Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have r : aeval y q = 0 := by simp only [q, map_sub, aeval_X_pow, aeval_C]; exact sub_self _
  refine ⟨P⟮y⟯.toSubfield, mem_adjoin_simple_self _ _, fun b m => P⟮y⟯.algebraMap_mem ⟨_, b, m, rfl⟩, fun a m => ?_⟩
  obtain ⟨g, rfl⟩ : a ∈ (aeval (R := P) y).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← adjoin_simple_toSubalgebra_of_isAlgebraic ⟨q, mo.ne_zero, r⟩]; exact m
  choose b b1 b2 using fun i => ((g %ₘ q).coeff i).2
  refine ⟨fun i => ⟨b i, b1 i⟩, ?_⟩
  have l : (g %ₘ q).natDegree < p := (natDegree_modByMonic_lt g mo fun o => by simp [o] at r).trans_eq natDegree_X_pow_sub_C
  show aeval y g = _
  rw [← aeval_modByMonic_eq_self_of_root r, aeval_eq_sum_range' l, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; exact congrArg (· * y ^ i.1) (b2 i).symm
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_prime_lt_one_algClosure : ‖(p : Qb p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem pow_sub_sq_ne_four_of_mul_pow_eq_one {n : ℕ} (hn : p = n + 2) (a : Qb p) (h : (n + 2) * a ^ (n + 1) = 1) : (a ^ (n + 2) - a) ^ 2 ≠ 4 := fun o => by
  have e : (n + 2 : Qb p) = p := by rw [show (p : Qb p) = (n + 2 : ℕ) from congrArg _ hn]; simp
  have a1 : 1 < ‖a‖ := not_le.1 fun l => by
    have := congrArg norm h
    rw [e, norm_mul, norm_pow, norm_one] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_prime_lt_one_algClosure (pow_le_one₀ (norm_nonneg _) l)).ne this
  have l : ‖a‖ < ‖a ^ (n + 2)‖ := by rw [norm_pow]; exact lt_self_pow₀ a1 (by omega)
  have := congrArg norm o
  rw [norm_pow, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact l.ne'), norm_neg, max_eq_left l.le] at this
  have : ‖((4 : ℕ) : Qb p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  push_cast at this
  nlinarith
theorem cm_fin (A : Finset (Qb p)) : ∃ (S : Subfield (Qb p)) (ϖ : Qb p), (A : Set (Qb p)) ⊆ S ∧ ϖ ∈ S ∧ ∀ c ∈ S, (c ≠ 0 → ∃ n : ℤ, ‖c‖ = ‖ϖ‖ ^ n) ∧ (‖c‖ ≤ 1 → ∃ i j, i < j ∧ ‖c ^ p ^ i - c ^ p ^ j‖ < 1) := by
  let S := adjoin ℚ_[p] (A : Set (Qb p))
  have : FiniteDimensional ℚ_[p] S := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ_[p] S.toSubmodule := this
  have : ProperSpace S.toSubmodule := FiniteDimensional.proper ℚ_[p] _
  have cp := isCompact_closedBall (0 : S.toSubmodule) 1
  obtain ⟨ϖ, h1, h2⟩ := (cp.of_isClosed_subset (IsUltrametricDist.isClosed_ball 0 1) Metric.ball_subset_closedBall).exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  replace h1 : ‖ϖ.1‖ < 1 := mem_ball_zero_iff.1 h1
  replace h2 : ∀ c ∈ S, ‖c‖ < 1 → ‖c‖ ≤ ‖ϖ.1‖ := fun c m l => h2 (a := ⟨c, m⟩) (mem_ball_zero_iff.2 l)
  have h0 : 0 < ‖ϖ.1‖ := lt_of_lt_of_le (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)) (h2 _ (S.natCast_mem p) norm_prime_lt_one_algClosure)
  refine ⟨S.toSubfield, ϖ, subset_adjoin _ _, ϖ.2, fun c m => ⟨fun c0 => ?_, fun l => ?_⟩⟩
  · obtain ⟨n, n1, n2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 c0) ((one_lt_inv₀ h0).2 h1)
    refine ⟨-(n + 1), ?_⟩
    rw [inv_zpow'] at n1 n2
    refine n2.eq_of_not_lt fun l => n1.not_ge ?_
    have := h2 (c / ϖ.1 ^ (-(n + 1))) (div_mem m (zpow_mem (show ϖ.1 ∈ S from ϖ.2) _)) (by rwa [norm_div, norm_zpow, div_lt_one (zpow_pos h0 _)])
    rwa [norm_div, norm_zpow, div_le_iff₀ (zpow_pos h0 _), ← zpow_one_add₀ h0.ne', show 1 + -(n + 1) = -n by ring] at this
  · obtain ⟨b, -, φ, h, t⟩ := cp.tendsto_subseq (x := fun i => ⟨c ^ p ^ i, show _ ∈ S from pow_mem m _⟩) fun i => mem_closedBall_zero_iff.2 (by rw [Submodule.coe_norm, norm_pow]; exact pow_le_one₀ (norm_nonneg _) l)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 t.cauchySeq 1 one_pos
    exact ⟨φ N, φ (N + 1), h N.lt_succ_self, by simpa [Subtype.dist_eq, dist_eq_norm] using hN N le_rfl (N + 1) N.le_succ⟩
theorem cm_abs {F : Type} [Field F] [Algebra (Qb p) F] {x : F} (t : Transcendental (Qb p) x) (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) : ∃ v : AbsoluteValue F ℝ, IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) ∧
    v x = 1 ∧ ∀ P : (Qb p)[X], v (aeval x P) < 1 → ∀ i, ‖P.coeff i‖ < 1 := by
  obtain ⟨⟨R, G⟩, h⟩ := MarkedExtensions₂.M.gaussPoints_holds (Qb p) F x t (unitBallValuationSubring₂ p)
  obtain ⟨h1, -, h2⟩ := h R G
  have ex : ∀ z, ∃ a, R.valuation z = R.valuation (algebraMap (Qb p) F a) := fun z => by
    by_cases o : z = 0
    · exact ⟨0, by simp [o]⟩
    obtain ⟨a, e⟩ := h2 z (al.1 z) o
    exact ⟨a⁻¹, by rw [map_inv₀, map_inv₀]; exact eq_inv_of_mul_eq_one_right (by rwa [← map_mul])⟩
  have le : ∀ a b : Qb p, R.valuation (algebraMap _ F a) ≤ R.valuation (algebraMap _ F b) ↔ ‖a‖ ≤ ‖b‖ := fun a b => by
    by_cases o : b = 0
    · simp [o]
    rw [← div_le_one (norm_pos_iff.2 o), ← norm_div, ← mem_unitBallValuationSubring_iff, ← G.1, ← R.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using o)]
  choose c hc using ex
  have l2 : ∀ a b, ‖c a‖ ≤ ‖c b‖ ↔ R.valuation a ≤ R.valuation b := fun a b => by rw [← le, ← hc, ← hc]
  have eq : ∀ z a, R.valuation z = R.valuation (algebraMap (Qb p) F a) → ‖c z‖ = ‖a‖ := fun z a e => le_antisymm ((le _ _).1 ((hc z).symm.trans e).le) ((le _ _).1 ((hc z).symm.trans e).ge)
  have na : ∀ a b, ‖c (a + b)‖ ≤ max ‖c a‖ ‖c b‖ := fun a b => by simp [l2]
  have o1 : ‖c 1‖ = 1 := (eq 1 1 (by simp)).trans norm_one
  refine ⟨⟨⟨fun z => ‖c z‖, fun a b => (eq _ (c a * c b) (by rw [map_mul, map_mul, map_mul, ← hc, ← hc])).trans (norm_mul _ _)⟩, fun _ => norm_nonneg _,
    fun z => by simpa using (congrArg (· = 0) (hc z)).symm.to_iff, fun a b => (na a b).trans (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))⟩, na, fun a => eq _ a rfl,
    (eq x 1 (by simpa using G.2 0 (zero_mem _))).trans norm_one, fun P l i => (abvValuationSubring_valuation_lt_one_iff _ _).1 ((h1 P).2.1 (not_le.1 fun o => l.not_ge ?_) i)⟩
  exact o1.ge.trans ((l2 _ _).2 (by simpa using o))
end ProPGrothendieck.CurveTowers.M
