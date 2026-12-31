import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
open Matrix Polynomial

variable {K : Type} [NormedField K]

theorem norm_mul_entry_le [IsUltrametricDist K] {ι : Type} [Fintype ι] (A B : Matrix ι ι K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : ι) : ‖(A * B) i j‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem norm_one_entry_le {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) : ‖(1 : Matrix ι ι K) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem norm_pow_entry_le [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι K) (hC : ∀ i j, ‖C i j‖ ≤ 1) :
    ∀ (k : ℕ) (i j : ι), ‖(C ^ k) i j‖ ≤ 1 := by
  intro k
  induction k with
  | zero => intro i j; rw [pow_zero]; exact norm_one_entry_le i j
  | succ k ih =>
    intro i j
    rw [pow_succ]
    simpa using norm_mul_entry_le (C ^ k) C zero_le_one zero_le_one ih hC i j

theorem norm_multiset_sum_le [IsUltrametricDist K] (s : Multiset K) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖x‖ ≤ c) : ‖s.sum‖ ≤ c := by
  induction s using Multiset.induction_on with
  | empty => simpa using hc
  | cons a s ih =>
    rw [Multiset.sum_cons]
    refine (IsUltrametricDist.norm_add_le_max a s.sum).trans (max_le (h a (Multiset.mem_cons_self a s)) ?_)
    exact ih fun x hx => h x (Multiset.mem_cons_of_mem hx)

theorem norm_multiset_prod_le_one (s : Multiset K) (h : ∀ x ∈ s, ‖x‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact mul_le_one₀ (h a (Multiset.mem_cons_self a s)) (norm_nonneg _)
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem norm_multiset_prod_le (s : Multiset K) {ε : ℝ} (hε1 : ε ≤ 1) (h : ∀ x ∈ s, ‖x‖ ≤ ε) (hs : s ≠ 0) :
    ‖s.prod‖ ≤ ε := by
  obtain ⟨a0, ha0⟩ := Multiset.exists_mem_of_ne_zero hs
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha0
  rw [Multiset.prod_cons, norm_mul]
  have ha := h _ (Multiset.mem_cons_self _ t)
  have ht : ‖t.prod‖ ≤ 1 := norm_multiset_prod_le_one t fun x hx =>
    (h x (Multiset.mem_cons_of_mem hx)).trans hε1
  calc ‖_‖ * ‖t.prod‖ ≤ ε * 1 := mul_le_mul ha ht (norm_nonneg _) ((norm_nonneg _).trans ha)
    _ = ε := mul_one ε

theorem norm_esymm_le [IsUltrametricDist K] (s : Multiset K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h : ∀ x ∈ s, ‖x‖ ≤ ε) {j : ℕ}
    (hj : 0 < j) : ‖s.esymm j‖ ≤ ε := by
  rw [Multiset.esymm]
  refine norm_multiset_sum_le _ hε0 fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  rw [Multiset.mem_powersetCard] at ht
  refine norm_multiset_prod_le t hε1 (fun y hy => h y (Multiset.mem_of_le ht.1 hy)) ?_
  intro h0
  rw [h0, Multiset.card_zero] at ht
  omega

variable [IsUltrametricDist K] [IsAlgClosed K]

theorem pow_card_entries_lt {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι K) (hC : ∀ i j, ‖C i j‖ ≤ 1)
    (hr : ∀ x ∈ C.charpoly.roots, ‖x‖ < 1) :
    ∃ ε < 1, ∀ i j, ‖(C ^ Fintype.card ι) i j‖ ≤ ε := by
  classical
  obtain ⟨ε, hε0, hε1, hεr⟩ : ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ ∀ x ∈ C.charpoly.roots, ‖x‖ ≤ ε := by
    by_cases h0 : C.charpoly.roots = 0
    · exact ⟨0, le_rfl, zero_lt_one, by simp [h0]⟩
    obtain ⟨x, hx, hmax⟩ := Multiset.exists_max_image (fun x : K => ‖x‖) h0
    exact ⟨‖x‖, norm_nonneg _, hr x hx, hmax⟩
  refine ⟨ε, hε1, ?_⟩
  have hmon := C.charpoly_monic
  have hdeg := C.charpoly_natDegree_eq_dim
  have hcard : C.charpoly.roots.card = C.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hcoef : ∀ k < Fintype.card ι, ‖C.charpoly.coeff k‖ ≤ ε := by
    intro k hk
    rw [Polynomial.coeff_eq_esymm_roots_of_card hcard (by omega), hmon.leadingCoeff, one_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
    exact norm_esymm_le _ hε0 hε1.le hεr (by omega)
  have hCH := C.aeval_self_charpoly
  have hlead : C.charpoly.coeff (Fintype.card ι) = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, one_smul, add_eq_zero_iff_neg_eq] at hCH
  intro i j
  rw [← hCH, Matrix.neg_apply, norm_neg, Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0 fun k hk => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  calc _ ≤ ε * 1 := mul_le_mul (hcoef k (Finset.mem_range.1 hk)) (norm_pow_entry_le C hC k i j) (norm_nonneg _) hε0
    _ = ε := mul_one ε
end ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
