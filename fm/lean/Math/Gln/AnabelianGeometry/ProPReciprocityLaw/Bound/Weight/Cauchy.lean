import Mathlib

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Weight

variable {σ A : Type} [CommRing A] {φ : A →+* ℂ} {Q : MvPolynomial σ A} {B r : ℝ} {m : ℕ}

theorem isClosed_setOf_norm_root_le {P : Polynomial (MvPolynomial σ A)} (hP : P.Monic)
    (φ : A →+* ℂ) {B : (σ → ℂ) → ℝ} (hB : Continuous B) :
    IsClosed {u | ∀ z, P.eval₂ (eval₂Hom φ u) z = 0 → ‖z‖ ≤ B u} := by
  have hc : ∀ z, Continuous fun u => P.eval₂ (eval₂Hom φ u) z := fun z => by
    simp only [Polynomial.eval₂_eq_sum_range, coe_eval₂Hom, ← MvPolynomial.eval_map]
    exact continuous_finsetSum _ fun k _ => (MvPolynomial.continuous_eval _).mul continuous_const
  convert isClosed_iInter fun z : ℂ =>
    isClosed_le (f := fun u => max 0 (‖z‖ - B u) ^ P.natDegree) (by fun_prop) (hc z).norm using 1
  ext u
  simp only [Set.mem_iInter]
  refine ⟨fun h z => ?_, fun h z hz => ?_⟩
  · have hs := IsAlgClosed.splits (P.map (eval₂Hom φ u))
    change (_ : ℝ) ≤ _
    rw [← Polynomial.eval_map, hs.eval_eq_prod_roots_of_monic (hP.map _),
      ← hP.natDegree_map (eval₂Hom φ u), hs.natDegree_eq_card_roots]
    have hr : ∀ w ∈ (P.map (eval₂Hom φ u)).roots, ‖w‖ ≤ B u := fun w hw =>
      h w (by rw [← Polynomial.eval_map]; exact Polynomial.isRoot_of_mem_roots hw)
    generalize (P.map (eval₂Hom φ u)).roots = s at hr
    induction s using Multiset.induction with
    | empty => simp
    | cons w s ih =>
      rw [Multiset.forall_mem_cons] at hr
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (max_le (norm_nonneg _) (by linarith [norm_sub_norm_le z w, hr.1]))
        (ih hr.2) (by positivity) (norm_nonneg _)
  · by_contra! hlt
    exact (pow_pos (lt_max_of_lt_right (sub_pos.2 hlt)) _).not_ge
      (le_trans (h z) (norm_le_zero_iff.2 hz))

variable [Fintype σ]

theorem norm_coeff_mul_pow_le (hr : 0 ≤ r) (h : ∀ u, ‖u‖ ≤ r → ‖eval₂ φ u Q‖ ≤ B) (μ : σ →₀ ℕ) :
    ‖φ (Q.coeff μ)‖ * r ^ ∑ i, μ i ≤ B := by
  classical
  by_cases hμ : μ ∈ Q.support
  swap
  · simpa [notMem_support_iff.1 hμ] using (norm_nonneg _).trans (h 0 (by simpa))
  obtain ⟨N, _, hN⟩ : ∃ N, NeZero N ∧ ∀ ν ∈ Q.support, ∀ i, ν i < N :=
    ⟨Q.totalDegree + 1, inferInstance, fun ν hν i =>
      Nat.lt_succ_of_le ((monomial_le_degreeOf i hν).trans (degreeOf_le_totalDegree Q i))⟩
  let χ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  have hχ : ∀ a b : ℕ, ∑ x, (r * χ x) ^ a * χ (-(x * b)) =
      r ^ a * (if (a - b : ZMod N) = 0 then Fintype.card (ZMod N) else 0 : ℕ) := fun a b => by
    rw [← AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, mul_assoc, ← χ.map_nsmul_eq_pow, ← χ.map_add_eq_mul]
    congr 2
    ring
  have e : ∑ k : σ → ZMod N, eval₂ φ (fun i => r * χ (k i)) Q * ∏ i, χ (-(k i * μ i)) =
      ∑ ν ∈ Q.support, φ (Q.coeff ν) * ∏ i, ∑ x, (r * χ x) ^ ν i * χ (-(x * μ i)) := by
    simp only [eval₂_eq', Finset.sum_mul, Fintype.prod_sum, Finset.mul_sum,
      Finset.prod_mul_distrib, mul_assoc]
    exact Finset.sum_comm
  simp only [hχ] at e
  rw [Finset.sum_eq_single_of_mem μ hμ] at e
  · have hle := (congrArg norm e).ge.trans (norm_sum_le_of_le (n := fun _ => B) _ fun k _ => by
      simpa using h (fun i => r * χ (k i))
        ((pi_norm_le_iff_of_nonneg hr).2 fun i => by simp [abs_of_nonneg hr]))
    have : 0 < N := NeZero.pos N
    refine le_of_mul_le_mul_right (a := (N : ℝ) ^ Fintype.card σ) ?_ (by positivity)
    simpa [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, abs_of_nonneg hr, mul_assoc,
      mul_comm B] using hle
  intro ν hν hne
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
  rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  simp [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hN ν hν i),
    Nat.mod_eq_of_lt (hN μ hμ i), hi]

theorem norm_coeff_le_of_growth (h : ∀ u, ‖eval₂ φ u Q‖ ≤ (2 + ‖u‖) ^ m) (μ : σ →₀ ℕ) :
    ‖φ (Q.coeff μ)‖ ≤ 2 ^ (2 * m) := by
  simpa using norm_coeff_mul_pow_le (B := 2 ^ (2 * m)) zero_le_one
    (fun u hu => (h u).trans (by rw [pow_mul]; gcongr; linarith)) μ

theorem totalDegree_le_of_growth (hφ : Function.Injective φ) (hB : 0 ≤ B)
    (h : ∀ u, ‖eval₂ φ u Q‖ ≤ (2 + ‖u‖) ^ m * B) : Q.totalDegree ≤ m := by
  refine Finset.sup_le fun μ hμ => ?_
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  by_contra! hm
  have h0 : 0 < ‖φ (Q.coeff μ)‖ :=
    norm_pos_iff.2 ((map_ne_zero_iff φ hφ).2 (mem_support_iff.1 hμ))
  obtain ⟨r, hr, hlt⟩ := ((Filter.eventually_ge_atTop 1).and
    ((Filter.tendsto_id.const_mul_atTop h0).eventually_gt_atTop (3 ^ m * B))).exists
  refine hlt.not_ge (le_of_mul_le_mul_right (a := r ^ m) ?_ (by positivity))
  calc _ = ‖φ (Q.coeff μ)‖ * r ^ (m + 1) := by rw [id]; ring
    _ ≤ ‖φ (Q.coeff μ)‖ * r ^ ∑ i, μ i := by gcongr; exact hm
    _ ≤ (3 * r) ^ m * B :=
      norm_coeff_mul_pow_le (by positivity) (fun u hu => (h u).trans (by gcongr; linarith)) μ
    _ = _ := by ring

theorem norm_eval₂_coeff_le {P : Polynomial (MvPolynomial σ A)} (hP : P.Monic)
    (h : ∀ u z, P.eval₂ (eval₂Hom φ u) z = 0 → ‖z‖ ≤ (2 + ‖u‖) ^ m) (k : ℕ) (u : σ → ℂ) :
    ‖eval₂ φ u (P.coeff k)‖ ≤ (2 + ‖u‖) ^ (m * (P.natDegree - k)) * P.natDegree.choose k := by
  simpa [pow_mul] using Polynomial.coeff_le_of_roots_le (f := eval₂Hom φ u) k hP
    (IsAlgClosed.splits _) fun z hz =>
      h u z (by rw [← Polynomial.eval_map]; exact Polynomial.isRoot_of_mem_roots hz)

end MainClauses.AnabelianReciprocity.ProP.Bound.Weight
