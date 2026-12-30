import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open MvPolynomial

namespace MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {A : Type} {B B' H : ℝ} {R R' : MvPolynomial A K} {n : ℕ}

noncomputable def l1 (σ : ℂ ≃+* ℂ) (R : MvPolynomial A K) : ℝ := ∑ μ ∈ R.support, ‖σ (R.coeff μ : ℂ)‖
def PSm (B : ℝ) (R : MvPolynomial A K) : Prop := (∀ μ, IsIntegral ℤ (R.coeff μ : ℂ)) ∧ ∀ σ, l1 σ R ≤ B

theorem subfield_coe_eq_algebraMap_complex (x : K) : (x : ℂ) = algebraMap K ℂ x := rfl
theorem subfield_coe_complex_add (x y : K) : ((x + y : K) : ℂ) = x + y := rfl
theorem subfield_coe_complex_mul (x y : K) : ((x * y : K) : ℂ) = x * y := rfl
theorem subfield_coe_complex_zero : ((0 : K) : ℂ) = 0 := rfl
theorem subfield_coe_complex_natCast (m : ℕ) : ((m : K) : ℂ) = m := map_natCast (algebraMap K ℂ) m
theorem subfield_coe_complex_sum {J : Type} (s : Finset J) (f : J → K) : ((∑ j ∈ s, f j : K) : ℂ) = ∑ j ∈ s, (f j : ℂ) :=
  map_sum (algebraMap K ℂ) f s

theorem coeff_l1_eq_sum_of_support_subset (σ : ℂ ≃+* ℂ) (R : MvPolynomial A K) {s : Finset (A →₀ ℕ)} (hs : R.support ⊆ s) :
    l1 σ R = ∑ μ ∈ s, ‖σ (R.coeff μ : ℂ)‖ :=
  Finset.sum_subset hs fun μ _ hμ => by rw [notMem_support_iff.1 hμ, subfield_coe_complex_zero, map_zero, norm_zero]

theorem coeff_l1_nonneg (σ : ℂ ≃+* ℂ) (R : MvPolynomial A K) : 0 ≤ l1 σ R :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coeff_l1_add_le (σ : ℂ ≃+* ℂ) (R R' : MvPolynomial A K) : l1 σ (R + R') ≤ l1 σ R + l1 σ R' := by
  classical
  rw [coeff_l1_eq_sum_of_support_subset σ (R + R') support_add, coeff_l1_eq_sum_of_support_subset σ R Finset.subset_union_left,
    coeff_l1_eq_sum_of_support_subset σ R' Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_add, subfield_coe_complex_add, map_add]
  exact norm_add_le _ _

theorem coeff_l1_sum_le (σ : ℂ ≃+* ℂ) {J : Type} (s : Finset J) (R : J → MvPolynomial A K) :
    l1 σ (∑ j ∈ s, R j) ≤ ∑ j ∈ s, l1 σ (R j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [l1]
  · intro j s hj ih
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (coeff_l1_add_le σ _ _).trans (by gcongr)

theorem coeff_l1_monomial_le (σ : ℂ ≃+* ℂ) (μ : A →₀ ℕ) (c : K) : l1 σ (monomial μ c) ≤ ‖σ (c : ℂ)‖ := by
  classical
  rw [coeff_l1_eq_sum_of_support_subset σ _ support_monomial_subset]
  simp

theorem isIntegral_coeff_add_complex (h : ∀ μ, IsIntegral ℤ (R.coeff μ : ℂ)) (k : ∀ μ, IsIntegral ℤ (R'.coeff μ : ℂ)) :
    ∀ μ, IsIntegral ℤ ((R + R').coeff μ : ℂ) := fun μ => by
  rw [MvPolynomial.coeff_add, subfield_coe_complex_add]; exact (h μ).add (k μ)

theorem isIntegral_coeff_sum_complex {J : Type} (s : Finset J) {R : J → MvPolynomial A K}
    (h : ∀ j ∈ s, ∀ μ, IsIntegral ℤ ((R j).coeff μ : ℂ)) :
    ∀ μ, IsIntegral ℤ ((∑ j ∈ s, R j).coeff μ : ℂ) := fun μ => by
  rw [coeff_sum, subfield_coe_complex_sum]; exact IsIntegral.sum _ fun j hj => h j hj μ

theorem isIntegral_coeff_monomial_complex {μ : A →₀ ℕ} {c : K} (h : IsIntegral ℤ (c : ℂ)) :
    ∀ ν, IsIntegral ℤ ((monomial μ c).coeff ν : ℂ) := fun ν => by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact h
  · rw [subfield_coe_complex_zero]; exact isIntegral_zero

theorem bound_nonneg_of_polySmall (h : PSm B R) : 0 ≤ B := (coeff_l1_nonneg (RingEquiv.refl ℂ) R).trans (h.2 _)

theorem small_finset_prod_complex {J : Type} (s : Finset J) {H : J → ℝ} {x : J → ℂ} (h : ∀ j ∈ s, IsSmallAlgebraicInteger (H j) (x j)) :
    IsSmallAlgebraicInteger (∏ j ∈ s, H j) (∏ j ∈ s, x j) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using isSmallAlgebraicInteger_natCast 1
  · intro j s hj ih h
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PSm.mono (h : PSm B R) (l : B ≤ B') : PSm B' R := ⟨h.1, fun σ => (h.2 σ).trans l⟩

theorem PSm.add (h : PSm B R) (k : PSm B' R') : PSm (B + B') (R + R') :=
  ⟨isIntegral_coeff_add_complex h.1 k.1, fun σ => (coeff_l1_add_le σ R R').trans (add_le_add (h.2 σ) (k.2 σ))⟩

theorem PSm.mul (h : PSm B R) (k : PSm B' R') : PSm (B * B') (R * R') := by
  classical
  have e : R * R' = ∑ a ∈ R.support, ∑ b ∈ R'.support,
      monomial (a + b) (R.coeff a * R'.coeff b) := by
    conv_lhs => rw [as_sum R, as_sum R']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => monomial_mul_monomial
  rw [e]
  refine ⟨isIntegral_coeff_sum_complex _ fun a _ => isIntegral_coeff_sum_complex _ fun b _ =>
    isIntegral_coeff_monomial_complex (by rw [subfield_coe_complex_mul]; exact (h.1 a).mul (k.1 b)), fun σ => ?_⟩
  calc l1 σ _ ≤ ∑ a ∈ R.support, ∑ b ∈ R'.support, ‖σ ((R.coeff a * R'.coeff b : K) : ℂ)‖ :=
        (coeff_l1_sum_le σ _ _).trans (Finset.sum_le_sum fun a _ =>
          (coeff_l1_sum_le σ _ _).trans (Finset.sum_le_sum fun b _ => coeff_l1_monomial_le σ _ _))
    _ = l1 σ R * l1 σ R' := by
        rw [l1, l1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [subfield_coe_complex_mul, map_mul, norm_mul]
    _ ≤ B * B' := mul_le_mul (h.2 σ) (k.2 σ) (coeff_l1_nonneg σ R') (bound_nonneg_of_polySmall h)

theorem polySmall_C {x : K} (h : IsSmallAlgebraicInteger B (x : ℂ)) : PSm B (C x : MvPolynomial A K) := by
  rw [C_apply]
  exact ⟨isIntegral_coeff_monomial_complex h.1, fun σ => (coeff_l1_monomial_le σ 0 x).trans (h.2 σ)⟩

theorem coeffNormBound_natCast (m : ℕ) : PSm m (m : MvPolynomial A K) := by
  rw [← map_natCast (C : K →+* MvPolynomial A K) m]
  exact polySmall_C (by rw [subfield_coe_complex_natCast]; exact isSmallAlgebraicInteger_natCast m)

theorem PSm.pow (h : PSm B R) (m : ℕ) : PSm (B ^ m) (R ^ m) := by
  induction m with
  | zero => simpa using coeffNormBound_natCast (A := A) (K := K) 1
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem polySmall_sum {J : Type} (s : Finset J) {B : J → ℝ} {R : J → MvPolynomial A K} (h : ∀ j ∈ s, PSm (B j) (R j)) :
    PSm (∑ j ∈ s, B j) (∑ j ∈ s, R j) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using coeffNormBound_natCast (A := A) (K := K) 0
  · intro j s hj ih h
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem polySmall_prod {J : Type} (s : Finset J) {B : J → ℝ} {R : J → MvPolynomial A K} (h : ∀ j ∈ s, PSm (B j) (R j)) :
    PSm (∏ j ∈ s, B j) (∏ j ∈ s, R j) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using coeffNormBound_natCast (A := A) (K := K) 1
  · intro j s hj ih h
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PSm.pderiv (h : PSm B R) (d : R.totalDegree ≤ n) (a : A) : PSm (n * B) (pderiv a R) := by
  classical
  have e : MvPolynomial.pderiv a R = ∑ μ ∈ R.support, monomial (μ - Finsupp.single a 1) (R.coeff μ * (μ a : K)) := by
    conv_lhs => rw [as_sum R]
    rw [map_sum]
    exact Finset.sum_congr rfl fun μ _ => pderiv_monomial
  have hμ : ∀ μ ∈ R.support, (μ a : ℝ) ≤ n := fun μ hm => by
    have h1 : (∑ i ∈ μ.support, μ i) ≤ R.totalDegree := le_totalDegree hm
    have h2 : μ a ≤ ∑ i ∈ μ.support, μ i := by
      by_cases ha : a ∈ μ.support
      · exact Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _) ha
      · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
    exact_mod_cast h2.trans (h1.trans d)
  rw [e]
  refine ⟨isIntegral_coeff_sum_complex _ fun μ _ => isIntegral_coeff_monomial_complex (by rw [subfield_coe_complex_mul, subfield_coe_complex_natCast]; exact (h.1 μ).mul (isSmallAlgebraicInteger_natCast _).1),
    fun σ => ?_⟩
  calc l1 σ _ ≤ ∑ μ ∈ R.support, ‖σ ((R.coeff μ * (μ a : K) : K) : ℂ)‖ :=
        (coeff_l1_sum_le σ _ _).trans (Finset.sum_le_sum fun μ _ => coeff_l1_monomial_le σ _ _)
    _ ≤ ∑ μ ∈ R.support, n * ‖σ (R.coeff μ : ℂ)‖ := Finset.sum_le_sum fun μ hm => by
        rw [subfield_coe_complex_mul, subfield_coe_complex_natCast, map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm (n : ℝ)]
        exact mul_le_mul_of_nonneg_left (hμ μ hm) (norm_nonneg _)
    _ = n * l1 σ R := by rw [l1, Finset.mul_sum]
    _ ≤ n * B := mul_le_mul_of_nonneg_left (h.2 σ) (Nat.cast_nonneg _)

theorem isAlgebraic_coe_complex_of_numberField [NumberField K] (x : K) : IsAlgebraic ℚ (x : ℂ) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map K.val).isAlgebraic

theorem polySmall_natCast_mul_of_small_coeff (Q : MvPolynomial A K) (d : ℕ) {H0 N : ℝ} (hH0 : 1 ≤ H0)
    (hN : (Q.support.card : ℝ) ≤ N) (hs : ∀ μ ∈ Q.support, IsSmallAlgebraicInteger H0 ((d : ℂ) * (Q.coeff μ : ℂ))) :
    PSm (H0 * N) ((d : MvPolynomial A K) * Q) := by
  classical
  rw [← map_natCast (C : K →+* MvPolynomial A K) d]
  have hc : ∀ μ ∈ Q.support, IsSmallAlgebraicInteger H0 (((C (d : K) * Q).coeff μ : K) : ℂ) := fun μ hμ => by
    rw [coeff_C_mul, subfield_coe_complex_mul, subfield_coe_complex_natCast]; exact hs μ hμ
  have hsub : (C (d : K) * Q).support ⊆ Q.support := fun μ hμ => by
    by_contra h'
    rw [mem_support_iff, coeff_C_mul, notMem_support_iff.1 h', mul_zero] at hμ
    exact hμ rfl
  refine ⟨fun μ => ?_, fun σ => ?_⟩
  · by_cases hμ : μ ∈ Q.support
    · exact (hc μ hμ).1
    · rw [coeff_C_mul, notMem_support_iff.1 hμ, mul_zero, subfield_coe_complex_zero]; exact isIntegral_zero
  rw [coeff_l1_eq_sum_of_support_subset σ _ hsub]
  calc _ ≤ ∑ μ ∈ Q.support, H0 :=
        Finset.sum_le_sum fun μ hμ => (hc μ hμ).2 σ
    _ = Q.support.card * H0 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * H0 := mul_le_mul_of_nonneg_right hN (zero_le_one.trans hH0)
    _ = H0 * N := mul_comm _ _

theorem exists_polySmall_natCast_mul [NumberField K] {J : Type} [Finite J] (Q : J → MvPolynomial A K) :
    ∃ (c : ℕ) (H : ℝ), c ≠ 0 ∧ 1 ≤ H ∧ ∀ j, PSm H ((c : MvPolynomial A K) * Q j) := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨d, H0, hd, hH0, hs⟩ := exists_common_denominator_small_family (J := Σ j, (Q j).support)
    (x := fun p => ((Q p.1).coeff p.2 : ℂ)) fun p => isAlgebraic_coe_complex_of_numberField _
  set N : ℕ := ∑ j, (Q j).support.card with hNdef
  refine ⟨d, H0 * ((N : ℝ) + 1), hd, ?_, fun j => polySmall_natCast_mul_of_small_coeff (Q j) d hH0 ?_ fun μ hμ => hs ⟨j, μ, hμ⟩⟩
  · have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact one_le_mul_of_one_le_of_one_le hH0 (by linarith)
  · have : (Q j).support.card ≤ N :=
      Finset.single_le_sum (f := fun j => (Q j).support.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact_mod_cast this.trans (Nat.le_succ _)

theorem PSm.eval (h : PSm B R) (d : R.totalDegree ≤ n) {den : ℂ} {z : A → ℂ} (h0 : IsSmallAlgebraicInteger H den)
    (hz : ∀ a, IsSmallAlgebraicInteger H (den * z a)) : IsSmallAlgebraicInteger (B * H ^ n) (den ^ n * aeval z R) := by
  classical
  have hH : 0 ≤ H := (norm_nonneg _).trans (h0.2 (RingEquiv.refl ℂ))
  have hsum : ∀ μ ∈ R.support, (∑ i ∈ μ.support, μ i) ≤ n := fun μ hμ =>
    (show (∑ i ∈ μ.support, μ i) ≤ R.totalDegree from le_totalDegree hμ).trans d
  have hX : ∀ μ ∈ R.support, IsSmallAlgebraicInteger (H ^ n) ((∏ a ∈ μ.support, (den * z a) ^ μ a) *
      den ^ (n - ∑ i ∈ μ.support, μ i)) := fun μ hμ => by
    have h1 := (small_finset_prod_complex μ.support fun a _ => (hz a).pow (μ a)).mul
      (h0.pow (n - ∑ i ∈ μ.support, μ i))
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.add_sub_of_le (hsum μ hμ)] at h1
    exact h1
  have e : den ^ n * aeval z R = ∑ μ ∈ R.support, (R.coeff μ : ℂ) *
      ((∏ a ∈ μ.support, (den * z a) ^ μ a) * den ^ (n - ∑ i ∈ μ.support, μ i)) := by
    conv_lhs => rw [as_sum R]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [aeval_monomial, ← subfield_coe_eq_algebraMap_complex, Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.add_sub_of_le (hsum μ hμ), pow_add]
    ring
  rw [e]
  refine ⟨IsIntegral.sum _ fun μ hμ => (h.1 μ).mul (hX μ hμ).1, fun σ => ?_⟩
  rw [map_sum]
  calc _ ≤ ∑ μ ∈ R.support, ‖σ (R.coeff μ : ℂ)‖ * H ^ n := norm_sum_le_of_le _ fun μ hμ => by
          rw [map_mul, norm_mul]; exact mul_le_mul_of_nonneg_left ((hX μ hμ).2 σ) (norm_nonneg _)
    _ = l1 σ R * H ^ n := by rw [l1, Finset.sum_mul]
    _ ≤ B * H ^ n := mul_le_mul_of_nonneg_right (h.2 σ) (pow_nonneg hH n)

theorem PSm.norm_le (h : PSm B R) (d : R.totalDegree ≤ n) {z : A → ℂ} (h1 : 1 ≤ H) (hz : ∀ a, ‖z a‖ ≤ H) :
    ‖aeval z R‖ ≤ B * H ^ n := by
  classical
  have hH : 0 ≤ H := zero_le_one.trans h1
  conv_lhs => rw [as_sum R]
  rw [map_sum]
  calc _ ≤ ∑ μ ∈ R.support, ‖(R.coeff μ : ℂ)‖ * H ^ n := norm_sum_le_of_le _ fun μ hμ => by
          rw [aeval_monomial, ← subfield_coe_eq_algebraMap_complex, norm_mul, Finsupp.prod, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ∏ i ∈ μ.support, ‖z i ^ μ i‖ ≤ ∏ i ∈ μ.support, H ^ μ i :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
                  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
            _ = H ^ ∑ i ∈ μ.support, μ i := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ H ^ n := pow_le_pow_right₀ h1
                ((show (∑ i ∈ μ.support, μ i) ≤ R.totalDegree from le_totalDegree hμ).trans d)
    _ = l1 (RingEquiv.refl ℂ) R * H ^ n := by rw [l1, Finset.sum_mul]; rfl
    _ ≤ B * H ^ n := mul_le_mul_of_nonneg_right (h.2 _) (pow_nonneg hH n)

end MumfordTateTateForms
