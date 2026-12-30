import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Filter Module Submodule Pointwise

variable {k A K : Type} [Field k] [CommRing A] [Algebra k A] [Field K] [Algebra k K] {t : ℕ}

theorem finite_pow {M : Type*} [Monoid M] {R : Set M} (hR : R.Finite) (n : ℕ) : (R ^ n).Finite := by
  classical
  lift R to Finset M using hR
  exact Finset.coe_pow R n ▸ Finset.finite_toSet _

theorem exists_pow_subset_span (g : MvPolynomial (Fin t) k →ₐ[k] A) (hg : g.Finite) {R : Set A} (hR : R.Finite) :
    ∃ C, ∀ n : ℕ, ∃ S : Finset A, S.card ≤ C * (n + 1) ^ t ∧ R ^ n ⊆ span k (S : Set A) := by
  classical
  let := g.toRingHom.toAlgebra
  obtain ⟨E, hE⟩ := hg.fg_top
  let m (a : Fin t →₀ ℕ) := g (.monomial a 1)
  let S (d) := Finset.image₂ (m · * ·) (Finset.Iic d) E
  let T (d) := span k (S d : Set A)
  have mem {a d e} (ha : a ≤ d) (he : e ∈ E) : m a * e ∈ T d :=
    subset_span (Finset.mem_image₂_of_mem (Finset.mem_Iic.2 ha) he)
  have mul {d d' x y} (hy : y ∈ T d) (h : ∀ a ≤ d, ∀ e ∈ E, x * (m a * e) ∈ T d') : x * y ∈ T d' :=
    (span_le (p := (T d').comap (.mulLeft k x))).2
      (Finset.forall_mem_image₂.2 fun a ha => h a (Finset.mem_Iic.1 ha)) hy
  have all (y) : ∀ᶠ d in atTop, y ∈ T d := by
    obtain ⟨q, -, rfl⟩ := mem_span_finset.1 (hE.ge (mem_top (x := y)))
    refine ((eventually_all_finset E).2 fun e he => ?_).mono fun d => sum_mem
    change ∀ᶠ d in atTop, g (q e) * e ∈ T d
    induction q e using MvPolynomial.induction_on' with
    | monomial a c =>
      refine (eventually_ge_atTop a).mono fun d hd => ?_
      simpa only [m, ← smul_mul_assoc, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one] using
        (T d).smul_mem c (mem hd he)
    | add _ _ h h' => exact (h.and h').mono fun d h => by simpa [add_mul] using add_mem h.1 h.2
  obtain ⟨d, h1, hd⟩ := ((all 1).and (hR.eventually_all.2 fun r _ =>
    (eventually_all_finset E).2 fun e _ => all (r * e))).exists
  refine ⟨(∏ i, (d i + 1)) * E.card, fun n => ⟨S ((n + 1) • d), (Finset.card_image₂_le ..).trans ?_, ?_⟩⟩
  · rw [mul_right_comm, Finsupp.card_Iic, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Nat.mul_le_mul_right _ ((Finset.prod_le_univ_prod_of_one_le (by simp)).trans
      (Finset.prod_le_prod fun i _ => ?_))
    simp only [Nat.card_Iic, Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  · induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ', Set.mul_subset_iff, succ_nsmul]
      refine fun r hr y hy => mul (ih hy) fun a ha e he => ?_
      rw [mul_left_comm]
      refine mul (hd r hr e he) fun b hb e he => ?_
      simpa only [m, ← mul_assoc, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one] using
        mem (add_le_add ha hb) he

variable {L : IntermediateField k K} {R : Set K}

theorem exists_finrank_pow_le (hL : Algebra.trdeg k L ≤ t) (hR : R.Finite) (hRL : R ⊆ L) :
    ∃ C, ∀ n : ℕ, finrank k (span k (R ^ n)) ≤ C * (n + 1) ^ t := by
  let A := Algebra.adjoin k R
  have : Algebra.FiniteType k A := .adjoin_of_finite hR
  obtain ⟨s, g, hi, hg⟩ := exists_finite_inj_algHom_of_fg k A
  have hs : s ≤ t := by
    simpa using (trdeg_le_of_injective g hi).trans <| (trdeg_le_of_injective _
      (Subalgebra.inclusion_injective (Algebra.adjoin_le (S := L.toSubalgebra) hRL))).trans hL
  obtain ⟨C, h⟩ := exists_pow_subset_span g hg (hR.preimage (f := A.val) Subtype.val_injective.injOn)
  refine ⟨C, fun n => ?_⟩
  obtain ⟨S, h₁, h₂⟩ := h n
  have : span k (R ^ n) ≤ (span k (S : Set A)).map A.val.toLinearMap := by
    have := Set.image_mono (f := A.val) h₂
    rw [Set.image_pow, Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩] at this
    exact span_le.2 this
  exact (finrank_mono this).trans <| (finrank_map_le ..).trans <| (finrank_span_finset_le_card S).trans <|
    h₁.trans (by gcongr)

theorem exists_doubling {h : ℕ → ℕ} {C : ℕ} (h0 : ∀ n, 0 < h n) (hC : ∀ n, h n ≤ C * (n + 1) ^ t) :
    ∃ N > 0, h (2 * N) ≤ 2 ^ (t + 1) * h N ∧ (N + 1) * h (2 * N) ≤ 2 ^ N := by
  have h₁ : ∃ᶠ N in atTop, h (2 * N) ≤ 2 ^ (t + 1) * h N := frequently_atTop.2 fun N => by
    by_contra! hN
    have (i : ℕ) : (2 ^ (t + 1)) ^ i ≤ h (2 ^ i * N) := by
      induction i with
      | zero => exact h0 _
      | succ i ih =>
        rw [pow_succ' _ i, pow_succ' _ i, mul_assoc]
        exact (Nat.mul_le_mul_left _ ih).trans (hN _ (Nat.le_mul_of_pos_left _ (by positivity))).le
    have (i : ℕ) : 2 ^ i ≤ C * (N + 1) ^ t := le_of_mul_le_mul_right (a := (2 ^ i) ^ t) (calc
      _ = (2 ^ (t + 1)) ^ i := by ring
      _ ≤ C * (2 ^ i * N + 2 ^ i) ^ t := (this i).trans ((hC _).trans (by gcongr; exact Nat.one_le_two_pow))
      _ = _ := by rw [← mul_add_one, mul_pow]; ring) (by positivity)
    exact (this _).not_gt Nat.lt_two_pow_self
  obtain ⟨N, h₁, h₂, h₃⟩ := (h₁.and_eventually ((eventually_gt_atTop 0).and
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (t + 1) one_lt_two).const_mul_left
      (C * 3 ^ (t + 1))).eventuallyLE)).exists
  refine ⟨N, h₂, h₁, ?_⟩
  calc _ ≤ 3 * N * (C * (3 * N) ^ t) := Nat.mul_le_mul (by omega) ((hC _).trans (by gcongr; omega))
    _ = C * 3 ^ (t + 1) * N ^ (t + 1) := by ring
    _ ≤ _ := by exact_mod_cast h₃

theorem exists_rows (hL : Algebra.trdeg k L ≤ t) (hR : R.Finite) (hRL : R ⊆ L) (h1 : 1 ∈ R) {z : K}
    (hz : Transcendental L z) : ∃ N > 0, ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℕ) (b : ι → K),
      0 < Fintype.card ι ∧ Fintype.card ι ≤ 2 ^ N ∧ Fintype.card ι * N ≤ 2 ^ (t + 2) * ∑ i, w i ∧
      (∀ i, w i ≤ N) ∧ (∀ i, b i ∈ R ^ (2 * N - w i)) ∧ (∀ n ≤ N, R ^ (2 * N - n) ⊆ span k (b '' {i | w i = n})) ∧
      LinearIndependent k fun i => z ^ w i * b i := by
  have (n : ℕ) := FiniteDimensional.span_of_finite k (finite_pow hR n)
  let h (n : ℕ) := finrank k (span k (R ^ n))
  have hm : Monotone h := fun _ _ hn => finrank_mono (span_mono (Set.pow_subset_pow_right h1 hn))
  have h0 (n) : 0 < h n := finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, subset_span (Set.one_mem_pow h1)⟩, by simp⟩
  obtain ⟨C, hC⟩ := exists_finrank_pow_le hL hR hRL
  obtain ⟨N, hN, h₁, h₂⟩ := exists_doubling h0 hC
  have (n : ℕ) : ∃ b : Fin (h n) → K, _ := exists_fun_fin_finrank_span_eq k (R ^ n)
  choose b hb hs hi using this
  have hcard : Fintype.card (Σ i : Fin (N + 1), Fin (h (2 * N - i))) ≤ (N + 1) * h (2 * N) := by
    simpa using Finset.sum_le_sum fun (i : Fin (N + 1)) (_ : i ∈ Finset.univ) => hm (Nat.sub_le (2 * N) i)
  refine ⟨N, hN, Σ i : Fin (N + 1), Fin (h (2 * N - i)), inferInstance, fun i => i.1, fun i => b _ i.2,
    Fintype.card_pos_iff.2 ⟨0, 0, h0 _⟩, hcard.trans h₂, ?_, fun i => i.1.is_le, fun i => hb _ _,
    fun n hn => span_le.1 ((hs _).ge.trans (span_mono ?_)), Fintype.linearIndependent_iff.2 fun c hc i => ?_⟩
  · calc _ ≤ (N + 1) * (2 ^ (t + 1) * h N) * N := by grw [hcard, h₁]
      _ = 2 ^ (t + 2) * ∑ i : Fin (N + 1), h N * i := by
        have := Finset.sum_range_id_mul_two (N + 1)
        rw [Finset.sum_range, Nat.add_sub_cancel] at this
        rw [← Finset.mul_sum, mul_right_comm, ← this]
        ring
      _ ≤ _ := by
        simp only [Fintype.sum_sigma, Fin.sum_const, smul_eq_mul]
        gcongr with i
        exact hm (by omega)
  · rintro _ ⟨j, rfl⟩
    exact ⟨⟨⟨n, by omega⟩, j⟩, rfl, rfl⟩
  · have hbL (n j) : b n j ∈ L := by
      obtain ⟨f, hf⟩ := Set.mem_pow.1 (hb n j)
      rw [← hf, List.prod_ofFn]
      exact prod_mem fun i _ => hRL (f i).2
    have := ((Polynomial.basisMonomials L).linearIndependent.comp _ (Fin.val_injective (n := N + 1))).map'
      (Polynomial.aeval z).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hz))
    have := Fintype.linearIndependent_iff.1 this
      (fun i => ⟨∑ j, c ⟨i, j⟩ • b _ j, sum_mem fun j _ => L.smul_mem (hbL _ j)⟩)
      (by simpa [Fintype.sum_sigma, IntermediateField.smul_def, Finset.sum_mul, mul_comm (z ^ _)] using hc) i.1
    exact Fintype.linearIndependent_iff.1 (hi _) _ (congrArg Subtype.val this) i.2

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
