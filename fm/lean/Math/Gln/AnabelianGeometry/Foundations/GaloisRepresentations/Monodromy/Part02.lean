import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.RootsOfUnityBoundedDegree
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
open Polynomial
variable {r : ℕ} [Fact r.Prime]
private theorem pw (x : PadicAlgCl r) (hx : ‖x‖ ≤ 1) (k : ℕ) : ‖1 - x ^ k‖ ≤ ‖1 - x‖ := by
  rw [← mul_neg_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

private theorem sep (x : PadicAlgCl r) (hx : IsOfFinOrder x) (h1 : x ≠ 1) : ‖(r : ℚ_[r])‖ ≤ ‖1 - x‖ := by
  obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 h1)
  have hz := (IsPrimitiveRoot.orderOf x).pow hx.orderOf_pos (hm.trans (mul_comm _ _))
  have e : ((p : ℕ) : PadicAlgCl r) = ∑ i ∈ Finset.range p, (1 - (x ^ m) ^ i) := by
    rw [Finset.sum_sub_distrib, hz.geom_sum_eq_zero hp.one_lt]; simp
  have : ‖((p : ℕ) : PadicAlgCl r)‖ ≤ ‖1 - x‖ := by
    rw [e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [← pow_mul]
    exact pw x hx.norm_eq_one.le _
  refine le_trans ?_ this
  rw [← map_natCast (algebraMap ℚ_[r] (PadicAlgCl r)), norm_algebraMap']
  by_cases h : p = r
  · rw [h]
  · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 (Ne.symm h))]
    exact Padic.norm_p_lt_one.le

private theorem int (x : PadicAlgCl r) (hx : IsOfFinOrder x) : IsIntegral ℤ_[r] x := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  exact IsIntegral.of_pow hn (h ▸ isIntegral_one)

private theorem low (x y : PadicAlgCl r) (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : aeval y (minpoly ℚ_[r] x) ≠ 0) :
    ‖(r : ℚ_[r])‖ ^ (minpoly ℚ_[r] x).natDegree ≤ ‖aeval y (minpoly ℚ_[r] x)‖ := by
  have hi : IsIntegral ℚ_[r] x := (int x hx).tower_top
  have hm := (minpoly.monic hi).map (algebraMap ℚ_[r] (PadicAlgCl r))
  have hs := IsAlgClosed.splits ((minpoly ℚ_[r] x).map (algebraMap ℚ_[r] (PadicAlgCl r)))
  rw [← natDegree_map (algebraMap ℚ_[r] (PadicAlgCl r)), hs.natDegree_eq_card_roots,
    ← eval_map_algebraMap, hs.eval_eq_prod_roots_of_monic hm]
  have H : ∀ z ∈ ((minpoly ℚ_[r] x).map (algebraMap ℚ_[r] (PadicAlgCl r))).roots, ‖(r : ℚ_[r])‖ ≤ ‖y - z‖ := by
    intro z hz
    have hz : aeval z (minpoly ℚ_[r] x) = 0 := by
      rw [← eval_map_algebraMap]; exact (mem_roots hm.ne_zero).1 hz
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    have h2 := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ_[r] x (p := X ^ n - 1) (by simp [h1])) hz
    have h3 : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by simpa [sub_eq_zero] using h2⟩
    have y0 := hy.isUnit.ne_zero
    obtain ⟨k, hk, h4⟩ := isOfFinOrder_iff_pow_eq_one.1 hy
    have h5 : IsOfFinOrder y⁻¹ := isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by simp [h4]⟩
    have := sep _ (h5.mul h3) (fun e => h (by rwa [(inv_mul_eq_one₀ y0).1 e]))
    rwa [← one_mul ‖1 - _‖, ← hy.norm_eq_one, ← norm_mul, mul_sub, mul_one, mul_inv_cancel_left₀ y0] at this
  generalize Polynomial.roots (R := PadicAlgCl r) _ = s at H
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (H a (by simp)) (ih fun z hz => H z (by simp [hz])) (by positivity) (by positivity)

theorem c8_holds : C8 := by
  intro r _ D
  have : NeZero (r ^ (D + 1)) := ⟨pow_ne_zero _ (Fact.out : r.Prime).ne_zero⟩
  have hf : {x : PadicAlgCl r | IsOfFinOrder x ∧ (minpoly ℚ_[r] x).natDegree ≤ D}.Finite := by
    refine Set.Finite.of_finite_fibers (fun x (i : Fin (D + 1)) =>
      PadicInt.toZModPow (D + 1) ((minpoly ℤ_[r] x).coeff i)) (Set.toFinite _) ?_
    rintro _ ⟨x, ⟨hx, dx⟩, rfl⟩
    refine ((minpoly ℚ_[r] x).rootSet_finite (PadicAlgCl r)).subset ?_
    rintro y ⟨⟨hy, dy⟩, e⟩
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero (int x hx).tower_top, by_contra fun h => ?_⟩
    have q0 : 0 < ‖(r : ℚ_[r])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : r.Prime).ne_zero)
    have h1 := (pow_lt_pow_right_of_lt_one₀ q0 Padic.norm_p_lt_one (Nat.lt_succ_of_le dx)).trans_le
      (low x y hx hy h)
    refine h1.not_ge ?_
    rw [← sub_zero (aeval y _), ← minpoly.aeval ℚ_[r] y, aeval_eq_sum_range' (Nat.lt_succ_of_le dx),
      aeval_eq_sum_range' (Nat.lt_succ_of_le dy), ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [← sub_smul, norm_smul, norm_pow, hy.norm_eq_one, one_pow, mul_one,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[r] (int x hx),
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[r] (int y hy), coeff_map, coeff_map, ← map_sub]
    have e1 := (congrFun e ⟨i, Finset.mem_range.1 hi⟩).symm
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow] at e1
    refine le_trans e1 (le_of_eq ?_)
    rw [Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
  refine ⟨∏ x ∈ hf.toFinset, orderOf x, Finset.prod_pos fun x hx => (hf.mem_toFinset.1 hx).1.orderOf_pos,
    fun x h1 h2 => orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (hf.mem_toFinset.2 ⟨h1, h2⟩))⟩
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
