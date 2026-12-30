import Gln.ForMathlib.NumberTheory.SphericalFunctions.CauchyPieri
import Gln.ForMathlib.Compatibility.MemLp

open Finset MvPolynomial

noncomputable section

namespace Science.SphericalFunctions

variable {A : Type*} [CommRing A] {n : ℕ}

private theorem exists_of_coeff_mul {f g : MvPolynomial (Fin n) A} {e : Fin n →₀ ℕ}
    (h : coeff e (f * g) ≠ 0) : ∃ a b, coeff a f ≠ 0 ∧ coeff b g ≠ 0 ∧ a + b = e := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 (support_mul f g (mem_support_iff.2 h))
  exact ⟨a, b, mem_support_iff.1 ha, mem_support_iff.1 hb, rfl⟩

private def Above (k : ℕ) (μ e : Fin n → ℕ) : Prop :=
  ∃ p : Fin n, p.val < k ∧ (∀ i < p, μ i ≤ e i) ∧ μ p < e p

private theorem Above.toLex_lt {k : ℕ} {μ e : Fin n → ℕ} (h : Above k μ e) : toLex μ < toLex e := by
  obtain ⟨p, -, h1, h2⟩ := h
  obtain ⟨q, hq, hmin⟩ := wellFounded_lt.has_min {i | μ i < e i} ⟨p, h2⟩
  refine ⟨q, fun i hi => le_antisymm (h1 i (hi.trans_le (not_lt.1 (hmin p h2)))) ?_, hq⟩
  exact not_lt.1 fun h => hmin i h hi

private def trunc (k : ℕ) (μ : Fin n → ℕ) (i : Fin n) : ℕ := if i.val < k then μ i else 0

private theorem prod_trunc_succ {M : Type*} [CommMonoid M] (f : Fin n → ℕ → M) (μ : Fin n → ℕ)
    (k : Fin n) (hf : f k 0 = 1) :
    ∏ i, f i (trunc (k + 1) μ i) = f k (μ k) * ∏ i, f i (trunc k μ i) := by
  rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase _ _ (mem_univ k)]
  simp only [trunc, lt_add_iff_pos_right, zero_lt_one, if_true, lt_irrefl, if_false, hf, one_mul]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have : i.val ≠ k.val := Fin.val_ne_of_ne (mem_erase.1 hi).1
  congr 1
  split_ifs <;> first | rfl | omega

private theorem exists_prod_qPoly [IsDomain A] [CharZero A] (t : A) (μ : Fin n → ℕ) {k : ℕ}
    (hk : k ≤ n) : ∃ h : MvPolynomial (Fin n) A, h.IsHomogeneous (∑ i, trunc k μ i) ∧
      (∀ e, coeff e h ≠ 0 → Above k μ e) ∧
      symmetrize t (∏ i, qPoly n t (trunc k μ i)) =
        symmetrize t (C (∏ i : Fin n, if trunc k μ i = 0 then 1 else 1 - t ^ (n - i)) *
          (∏ i, X i ^ trunc k μ i) + h) := by
  induction k with
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by simp, by simp [trunc, qPoly, qValue_zero]⟩
  | succ k ih =>
    obtain ⟨h, hh, ha, he⟩ := ih (by omega)
    let κ : Fin n := ⟨k, hk⟩
    have e1 := prod_trunc_succ (fun _ s => qPoly n t s) μ κ (qValue_zero _ _)
    have e2 := prod_trunc_succ (fun i s => if s = 0 then 1 else 1 - t ^ (n - i)) μ κ (if_pos rfl)
    have e3 := prod_trunc_succ (fun i s => (X i ^ s : MvPolynomial (Fin n) A)) μ κ (pow_zero _)
    have e4 : ∑ i, trunc (k + 1) μ i = μ κ + ∑ i, trunc k μ i :=
      prod_trunc_succ (M := Multiplicative ℕ) (fun _ s => s) μ κ rfl
    simp only [κ] at e1 e2 e3
    rw [e1, e2, e3, e4]
    have hab (e : Fin n → ℕ) (h : Above k μ e) : Above (k + 1) μ e :=
      h.imp fun p hp => ⟨by omega, hp.2⟩
    by_cases hr : μ κ = 0
    · refine ⟨h, by rwa [hr, zero_add], fun e h => hab e (ha e h), ?_⟩
      simp only [κ] at hr
      simpa [hr, qPoly, qValue_zero] using he
    set c := ∏ i : Fin n, if trunc k μ i = 0 then 1 else 1 - t ^ (n - i)
    set M : MvPolynomial (Fin n) A := ∏ i, X i ^ trunc k μ i with hM
    let ι : Fin (n - k - 1 + 1) → Fin n := fun j => ⟨k + j, by omega⟩
    have hι : StrictMono ι := fun a b hab => by simpa [ι] using hab
    have hrange (x : Fin n) : x ∈ Set.range ι ↔ k ≤ x.val :=
      ⟨fun ⟨j, hj⟩ => hj ▸ Nat.le_add_right _ _,
        fun hx => ⟨⟨x - k, by omega⟩, Fin.ext (by simp [ι]; omega)⟩⟩
    set D := qPoly n t (μ κ) - rename ι (qPoly _ t (μ κ)) with hD
    refine ⟨qPoly n t (μ κ) * h + C c * M * D, ?_, fun e he => ?_, ?_⟩
    · refine ((qPoly_isHomogeneous t _).mul hh).add ?_
      rw [add_comm, mul_assoc]
      refine IsHomogeneous.C_mul (IsHomogeneous.mul ?_ ?_) _
      · exact IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X_pow _ _
      · exact (qPoly_isHomogeneous t _).sub (qPoly_isHomogeneous t _).rename_isHomogeneous
    · rw [CompatibilityTheory.MvPolynomial.coeff_add] at he
      by_cases h1 : coeff e (qPoly n t (μ κ) * h) = 0
      · rw [h1, zero_add, mul_assoc, CompatibilityTheory.MvPolynomial.coeff_C_mul] at he
        obtain ⟨a, b, ha', hb, rfl⟩ := exists_of_coeff_mul (right_ne_zero_of_mul he)
        rw [hM, prod_X_pow_eq_monomial_equiv, CompatibilityTheory.MvPolynomial.coeff_monomial] at ha'
        obtain rfl : Finsupp.equivFunOnFinite.symm (trunc k μ) = a := by
          by_contra hne
          exact ha' (if_neg hne)
        obtain ⟨p, hp, hpk⟩ : ∃ p ∈ b.support, p.val < k := by
          by_contra! hc
          have hs : (b.support : Set (Fin n)) ⊆ Set.range ι := fun p hp => (hrange p).2 (hc p hp)
          apply hb
          rw [← b.mapDomain_comapDomain ι hι.injective hs, hD, CompatibilityTheory.MvPolynomial.coeff_sub,
            CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hι.injective, ← CompatibilityTheory.MvPolynomial.coeff_killCompl hι.injective,
            killCompl_qPoly, sub_self]
        refine ⟨p, by omega, fun i hi => ?_, ?_⟩
        · have : i.val < k := lt_trans hi hpk
          simp [trunc, this]
        · simpa [trunc, hpk, pos_iff_ne_zero] using hp
      · obtain ⟨a, b, -, hb, rfl⟩ := exists_of_coeff_mul h1
        obtain ⟨p, hp, h2, h3⟩ := ha b hb
        exact ⟨p, by omega, fun i hi => (h2 i hi).trans (by simp), h3.trans_le (by simp)⟩
    · have hinv (σ : Equiv.Perm (Fin n)) (hσ : ∀ x ∉ Set.range ι, σ x = x) :
          rename σ (C c * M) = C c * M := by
        rw [map_mul, rename_C]
        congr 1
        rw [hM, map_prod]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i.val < k
        · rw [map_pow, rename_X, hσ i (by rw [hrange]; omega)]
        · simp [trunc, hi]
      have h1 := symmetrize_mul_rename t hι
        ⟨fun a ha b _ x hx => (hrange x).2 (((hrange a).1 ha).trans hx.1)⟩ hinv
        (symmetrize_qPoly t hr)
      rw [symmetrize_mul t (qPoly_isSymmetric t _), he, ← symmetrize_mul t (qPoly_isSymmetric t _),
        if_neg hr, map_add (symmetrize t) (C _ * _)]
      have h2 : n - k - 1 + 1 = n - k := by omega
      have h3 : ι 0 = κ := rfl
      simp only [map_mul, map_pow, rename_C, rename_X, h3] at h1
      rw [show t ^ (n - k - 1 + 1) = t ^ (n - k) by rw [h2]] at h1
      have h4 : qPoly n t (μ κ) * (C c * M + h) =
          C c * M * rename ι (qPoly _ t (μ κ)) + (qPoly n t (μ κ) * h + C c * M * D) := by
        rw [hD]; ring
      rw [h4, map_add, h1]
      congr 2
      simp only [map_mul, κ]
      ring

theorem prod_qPoly_sub_mem [IsDomain A] [CharZero A] (t : A) (μ : Fin n → ℕ) :
    C (qFactorial t n) * ∏ i, qPoly n t (μ i) -
      (∏ i : Fin n, if μ i = 0 then 1 else 1 - t ^ (n - i)) • symmetrize t (∏ i, X i ^ μ i) ∈
      symmetrizeSpan t (∑ i, μ i) fun κ => toLex μ < toLex κ := by
  obtain ⟨h, hh, ha, he⟩ := exists_prod_qPoly t μ le_rfl
  have ht : trunc n μ = μ := funext fun i => if_pos i.2
  have hs : (∏ i, qPoly n t (μ i)).IsSymmetric :=
    prod_mem (S := symmetricSubalgebra (Fin n) A) fun i _ => qPoly_isSymmetric t _
  rw [ht] at hh he
  rw [← mul_one (∏ i, qPoly n t (μ i)), symmetrize_mul t hs, symmetrize_one, map_add,
    ← smul_eq_C_mul, map_smul] at he
  rw [mul_comm, he, add_sub_cancel_left, h.as_sum, map_sum]
  refine sum_mem fun e he => ?_
  have he' := CompatibilityTheory.MvPolynomial.mem_support_iff.1 he
  have h1 := symmetrize_mem_symmetrizeSpan t e
  have h2 : ∑ i, e i = ∑ i, μ i := by
    rw [← hh he', Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [prod_X_pow_eq_monomial_equiv, Finsupp.equivFunOnFinite_symm_coe, h2] at h1
  (first | (unfold MvPolynomial.coeff at *; (rw [← mul_one (coeff e h), ← smul_eq_mul, ← smul_monomial, map_smul])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [← mul_one (coeff e h), ← smul_eq_mul, ← smul_monomial, map_smul])) | ((first | rewrite [← mul_one (coeff e h)] | (unfold MvPolynomial.coeff; rewrite [← mul_one (coeff e h)]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← mul_one (coeff e h)]) | (have hh_ := mul_one (coeff e h); unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @mul_one (coeff e h); unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← mul_one (coeff e h)] | simp only [← mul_one (coeff e h)] | skip); (first | rewrite [← smul_eq_mul] | (unfold MvPolynomial.coeff; rewrite [← smul_eq_mul]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← smul_eq_mul]) | (have hh_ := smul_eq_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @smul_eq_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← smul_eq_mul] | simp only [← smul_eq_mul] | skip); (first | rewrite [← smul_monomial] | (unfold MvPolynomial.coeff; rewrite [← smul_monomial]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← smul_monomial]) | (have hh_ := smul_monomial; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @smul_monomial; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← smul_monomial] | simp only [← smul_monomial] | skip); (first | rewrite [map_smul] | (unfold MvPolynomial.coeff; rewrite [map_smul]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [map_smul]) | (have hh_ := map_smul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @map_smul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [map_smul] | simp only [map_smul] | skip); (try with_reducible rfl)))
  refine Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_mono ?_) h1)
  rintro κ ⟨h₁, h₂, h₃⟩
  exact ⟨h₁, h₂, (ha e he').toLex_lt.trans_le h₃⟩

end Science.SphericalFunctions
