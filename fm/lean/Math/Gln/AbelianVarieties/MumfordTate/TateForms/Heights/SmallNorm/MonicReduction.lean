import Mathlib

open MvPolynomial NumberField
namespace MumfordTateTateForms.LU

section lugRedAux
variable {K : Type} [Field K] [NumberField K]

noncomputable def integerSize (a : 𝓞 K) : ℝ := ∑ σ : K →+* ℂ, ‖σ (algebraMap (𝓞 K) K a)‖

lemma integerSize_nonneg (a : 𝓞 K) : 0 ≤ integerSize a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma integerSize_zero : integerSize (0 : 𝓞 K) = 0 := by simp [integerSize]

lemma integerSize_neg (a : 𝓞 K) : integerSize (-a) = integerSize a := by simp [integerSize]

lemma norm_embedding_le_integerSize (a : 𝓞 K) (σ : K →+* ℂ) : ‖σ (algebraMap (𝓞 K) K a)‖ ≤ integerSize a :=
  Finset.single_le_sum (f := fun τ : K →+* ℂ => ‖τ (algebraMap (𝓞 K) K a)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ σ)

lemma integerSize_add_le (a b : 𝓞 K) : integerSize (a + b) ≤ integerSize a + integerSize b := by
  unfold integerSize
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun σ _ => by simpa only [map_add] using norm_add_le _ _

lemma integerSize_mul_le (a b : 𝓞 K) : integerSize (a * b) ≤ integerSize a * integerSize b := by
  calc integerSize (a * b)
      = ∑ σ : K →+* ℂ, ‖σ (algebraMap (𝓞 K) K a)‖ * ‖σ (algebraMap (𝓞 K) K b)‖ := by
        simp only [integerSize, map_mul, norm_mul]
    _ ≤ ∑ σ : K →+* ℂ, ‖σ (algebraMap (𝓞 K) K a)‖ * integerSize b :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (norm_embedding_le_integerSize b σ) (norm_nonneg _)
    _ = integerSize a * integerSize b := by rw [← Finset.sum_mul]; rfl

noncomputable def bivariatePolynomialSize (Q : MvPolynomial Bool (𝓞 K)) : ℝ :=
  ∑ m ∈ Q.support, integerSize (Q.coeff m)

lemma bivariatePolynomialSize_nonneg (Q : MvPolynomial Bool (𝓞 K)) : 0 ≤ bivariatePolynomialSize Q :=
  Finset.sum_nonneg fun _ _ => integerSize_nonneg _

lemma bivariatePolynomialSize_eq_of_subset (Q : MvPolynomial Bool (𝓞 K)) {s : Finset (Bool →₀ ℕ)}
    (h : Q.support ⊆ s) : bivariatePolynomialSize Q = ∑ m ∈ s, integerSize (Q.coeff m) := by
  unfold bivariatePolynomialSize
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, integerSize_zero]

lemma bivariatePolynomialSize_add_le (Q R : MvPolynomial Bool (𝓞 K)) :
    bivariatePolynomialSize (Q + R) ≤ bivariatePolynomialSize Q + bivariatePolynomialSize R := by
  classical
  rw [bivariatePolynomialSize_eq_of_subset (Q + R) (s := Q.support ∪ R.support) MvPolynomial.support_add,
    bivariatePolynomialSize_eq_of_subset Q (s := Q.support ∪ R.support) Finset.subset_union_left,
    bivariatePolynomialSize_eq_of_subset R (s := Q.support ∪ R.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact integerSize_add_le _ _

lemma bivariatePolynomialSize_sum_le {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial Bool (𝓞 K)) :
    bivariatePolynomialSize (∑ i ∈ s, F i) ≤ ∑ i ∈ s, bivariatePolynomialSize (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bivariatePolynomialSize]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (bivariatePolynomialSize_add_le _ _).trans (add_le_add le_rfl ih)

lemma integerSize_coeff_le (Q : MvPolynomial Bool (𝓞 K)) (m : Bool →₀ ℕ) :
    integerSize (Q.coeff m) ≤ bivariatePolynomialSize Q := by
  by_cases hm : m ∈ Q.support
  · exact Finset.single_le_sum (f := fun m => integerSize (Q.coeff m))
      (fun _ _ => integerSize_nonneg _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, integerSize_zero]; exact bivariatePolynomialSize_nonneg Q

lemma bivariatePolynomialSize_monomial (s : Bool →₀ ℕ) (a : 𝓞 K) : bivariatePolynomialSize (monomial s a) = integerSize a := by
  classical
  rw [bivariatePolynomialSize_eq_of_subset _ support_monomial_subset, Finset.sum_singleton, coeff_monomial,
    if_pos rfl]

lemma bivariatePolynomialSize_mul_le (Q R : MvPolynomial Bool (𝓞 K)) :
    bivariatePolynomialSize (Q * R) ≤ bivariatePolynomialSize Q * bivariatePolynomialSize R := by
  have hQR : Q * R = ∑ m ∈ Q.support, ∑ m' ∈ R.support,
      monomial (m + m') (Q.coeff m * R.coeff m') := by
    calc Q * R = (∑ m ∈ Q.support, monomial m (Q.coeff m)) *
          ∑ m' ∈ R.support, monomial m' (R.coeff m') := by rw [← Q.as_sum, ← R.as_sum]
      _ = _ := by rw [Finset.sum_mul_sum]; simp only [monomial_mul]
  rw [hQR]
  calc bivariatePolynomialSize (∑ m ∈ Q.support, ∑ m' ∈ R.support, monomial (m + m') (Q.coeff m * R.coeff m'))
      ≤ ∑ m ∈ Q.support, bivariatePolynomialSize (∑ m' ∈ R.support, monomial (m + m') (Q.coeff m * R.coeff m')) :=
        bivariatePolynomialSize_sum_le _ _
    _ ≤ ∑ m ∈ Q.support, ∑ m' ∈ R.support, integerSize (Q.coeff m) * integerSize (R.coeff m') :=
        Finset.sum_le_sum fun m _ => (bivariatePolynomialSize_sum_le _ _).trans (Finset.sum_le_sum fun m' _ =>
          (bivariatePolynomialSize_monomial _ _).le.trans (integerSize_mul_le _ _))
    _ = bivariatePolynomialSize Q * bivariatePolynomialSize R := by rw [bivariatePolynomialSize, bivariatePolynomialSize, Finset.sum_mul_sum]

lemma bivariate_monomial_eq_C_mul_X_pow (m : Bool →₀ ℕ) (a : 𝓞 K) :
    monomial m a = C a * X false ^ (m false) * X true ^ (m true) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_bool]
  ring

lemma degreeOf_C_mul_X_pow_mul_le (a : 𝓞 K) (x : ℕ) (R : MvPolynomial Bool (𝓞 K)) :
    (C a * X false ^ x * R).degreeOf true ≤ R.degreeOf true ∧
    (C a * X false ^ x * R).degreeOf false ≤ x + R.degreeOf false := by
  constructor
  · calc _ ≤ (C a * X false ^ x).degreeOf true + R.degreeOf true := degreeOf_mul_le _ _ _
      _ ≤ ((C a : MvPolynomial Bool (𝓞 K)).degreeOf true +
            (X false ^ x : MvPolynomial Bool (𝓞 K)).degreeOf true) + R.degreeOf true :=
          Nat.add_le_add_right (degreeOf_mul_le _ _ _) _
      _ = R.degreeOf true := by rw [degreeOf_C, degreeOf_X_pow_of_ne _ (by decide)]; simp
  · calc _ ≤ (C a * X false ^ x).degreeOf false + R.degreeOf false := degreeOf_mul_le _ _ _
      _ ≤ ((C a : MvPolynomial Bool (𝓞 K)).degreeOf false +
            (X false ^ x : MvPolynomial Bool (𝓞 K)).degreeOf false) + R.degreeOf false :=
          Nat.add_le_add_right (degreeOf_mul_le _ _ _) _
      _ ≤ x + R.degreeOf false := by
          rw [degreeOf_C, zero_add]
          refine Nat.add_le_add_right ((degreeOf_pow_le _ _ _).trans ?_) _
          rw [degreeOf_X]; simp

lemma bivariate_exponent_sum_le_totalDegree {P : MvPolynomial Bool (𝓞 K)} {μ : Bool →₀ ℕ} (h : μ ∈ P.support) :
    μ false + μ true ≤ P.totalDegree := by
  have := le_totalDegree h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at this
  omega

lemma bivariate_card_support_le_sq (P : MvPolynomial Bool (𝓞 K)) :
    (P.support.card : ℝ) ≤ ((P.totalDegree : ℝ) + 1) ^ 2 := by
  classical
  have hsub : P.support ⊆ ((Finset.range (P.totalDegree + 1)) ×ˢ
      (Finset.range (P.totalDegree + 1))).image
      (fun ab : ℕ × ℕ => Finsupp.single false ab.1 + Finsupp.single true ab.2) := by
    intro μ hμ
    have h := bivariate_exponent_sum_le_totalDegree hμ
    refine Finset.mem_image.mpr ⟨(μ false, μ true), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    ext b; cases b <;> simp
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_range] at h1
  have h2 : (P.support.card : ℝ) ≤ ((P.totalDegree + 1) * (P.totalDegree + 1) : ℕ) := by
    exact_mod_cast h1
  push_cast at h2
  nlinarith [h2]

lemma exists_monic_remainder_X_pow_size_le (f : MvPolynomial Bool (𝓞 K)) (δ : ℕ) (h : (f - X true ^ δ).degreeOf true < δ) :
    ∃ (D : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ k : ℕ, ∃ R : MvPolynomial Bool (𝓞 K), f ∣ X true ^ k - R ∧
      R.degreeOf true < δ ∧ R.degreeOf false ≤ D * k ∧ bivariatePolynomialSize R ≤ B ^ (k + 1) := by
  classical
  set g := f - X true ^ δ with hg
  have hf : f = g + X true ^ δ := by rw [hg]; ring
  have hlt : ∀ μ ∈ g.support, μ true < δ := fun μ hμ =>
    lt_of_le_of_lt (monomial_le_degreeOf true hμ) h
  refine ⟨g.degreeOf false, max 1 (max (integerSize (1 : 𝓞 K)) (bivariatePolynomialSize g)), le_max_left _ _, ?_⟩
  set D := g.degreeOf false with hD
  set B := max 1 (max (integerSize (1 : 𝓞 K)) (bivariatePolynomialSize g)) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBone : integerSize (1 : 𝓞 K) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBg : bivariatePolynomialSize g ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  by_cases hk : k < δ
  · refine ⟨X true ^ k, by simp, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt ((degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X]; simp)) hk
    · rw [degreeOf_X_pow_of_ne _ (by decide)]; exact Nat.zero_le _
    · rw [X_pow_eq_monomial, bivariatePolynomialSize_monomial]
      calc integerSize (1 : 𝓞 K) ≤ B := hBone
        _ = B ^ 0 * B := by ring
        _ ≤ B ^ k * B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (Nat.zero_le _))
            (by linarith)
        _ = B ^ (k + 1) := by ring
  · push_neg at hk
    choose! R hR using ih
    refine ⟨∑ μ ∈ g.support, C (-(g.coeff μ)) * X false ^ (μ false) * R (k - δ + μ true),
      ?_, ?_, ?_, ?_⟩
    · have hdvd : ∀ μ ∈ g.support, f ∣ C (-(g.coeff μ)) * X false ^ (μ false) *
          (X true ^ (k - δ + μ true) - R (k - δ + μ true)) :=
        fun μ hμ => Dvd.dvd.mul_left (hR _ (by have := hlt μ hμ; omega)).1 _
      have hg_sum : X true ^ (k - δ) * g = ∑ μ ∈ g.support,
          C (g.coeff μ) * X false ^ (μ false) * X true ^ (k - δ + μ true) := by
        conv_lhs => rw [g.as_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [bivariate_monomial_eq_C_mul_X_pow]; ring
      have hS : ∑ μ ∈ g.support, C (-(g.coeff μ)) * X false ^ (μ false) *
          (X true ^ (k - δ + μ true) - R (k - δ + μ true)) = -(X true ^ (k - δ) * g) -
          ∑ μ ∈ g.support, C (-(g.coeff μ)) * X false ^ (μ false) * R (k - δ + μ true) := by
        rw [hg_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [map_neg]; ring
      have hpow : X true ^ (k - δ) * X true ^ δ = (X true ^ k : MvPolynomial Bool (𝓞 K)) := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      have hid : X true ^ k - ∑ μ ∈ g.support, C (-(g.coeff μ)) * X false ^ (μ false) *
          R (k - δ + μ true) = X true ^ (k - δ) * f + ∑ μ ∈ g.support,
          C (-(g.coeff μ)) * X false ^ (μ false) *
          (X true ^ (k - δ + μ true) - R (k - δ + μ true)) := by
        rw [hS, hf, ← hpow]; ring
      rw [hid]
      exact dvd_add (dvd_mul_left f _) (Finset.dvd_sum hdvd)
    · refine lt_of_le_of_lt (degreeOf_sum_le _ _ _) ?_
      rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le h)]
      intro μ hμ
      exact lt_of_le_of_lt (degreeOf_C_mul_X_pow_mul_le _ _ _).1 (hR _ (by have := hlt μ hμ; omega)).2.1
    · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun μ hμ => ?_)
      have h1 : μ false ≤ D := monomial_le_degreeOf false hμ
      have h2 := hlt μ hμ
      have h3 := (hR (k - δ + μ true) (by omega)).2.2.1
      have h4 : D * (k - δ + μ true) + D ≤ D * k := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      calc _ ≤ μ false + (R (k - δ + μ true)).degreeOf false := (degreeOf_C_mul_X_pow_mul_le _ _ _).2
        _ ≤ D + D * (k - δ + μ true) := Nat.add_le_add h1 h3
        _ ≤ D * k := by rw [add_comm]; exact h4
    · calc bivariatePolynomialSize (∑ μ ∈ g.support, C (-(g.coeff μ)) * X false ^ (μ false) * R (k - δ + μ true))
          ≤ ∑ μ ∈ g.support, bivariatePolynomialSize (C (-(g.coeff μ)) * X false ^ (μ false) *
              R (k - δ + μ true)) := bivariatePolynomialSize_sum_le _ _
        _ ≤ ∑ μ ∈ g.support, integerSize (g.coeff μ) * B ^ k := by
            refine Finset.sum_le_sum fun μ hμ => ?_
            have hμδ := hlt μ hμ
            refine (bivariatePolynomialSize_mul_le _ _).trans ?_
            rw [C_mul_X_pow_eq_monomial, bivariatePolynomialSize_monomial, integerSize_neg]
            exact mul_le_mul_of_nonneg_left (((hR _ (by omega)).2.2.2).trans
              (pow_le_pow_right₀ hB1 (by omega))) (integerSize_nonneg _)
        _ = bivariatePolynomialSize g * B ^ k := by rw [bivariatePolynomialSize, Finset.sum_mul]
        _ ≤ B * B ^ k := mul_le_mul_of_nonneg_right hBg (pow_nonneg (by linarith) k)
        _ = B ^ (k + 1) := by ring

end lugRedAux

theorem exists_monic_reduction_coeff_bound {K : Type} [Field K] [NumberField K] (f : MvPolynomial Bool (𝓞 K)) (δ : ℕ) (h : (f - X true ^ δ).degreeOf true < δ) :
    ∃ C : ℕ, ∀ (H : ℝ) (P : MvPolynomial Bool (𝓞 K)) (n : ℕ) (e : Fin n × Fin δ), 1 ≤ H → (P.totalDegree : ℝ) ≤ H →
      (∀ μ (σ : K →+* ℂ), ‖σ (P.coeff μ : 𝓞 K)‖ ≤ Real.exp H) → (e.1 : ℕ) + C * H < n → ∃ c : Fin n × Fin δ → 𝓞 K,
        f ∣ P * (X false ^ (e.1 : ℕ) * X true ^ (e.2 : ℕ)) - ∑ e', MvPolynomial.C (c e') * (X false ^ (e'.1 : ℕ) * X true ^ (e'.2 : ℕ)) ∧
        ∀ e' (σ : K →+* ℂ), ‖σ (c e')‖ ≤ Real.exp (C * H) := by
  classical
  obtain ⟨D, B, hB1, hRk⟩ := exists_monic_remainder_X_pow_size_le f δ h
  choose R hR using hRk
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) h
  set card := Fintype.card (K →+* ℂ) with hcard
  set Lc := ⌈Real.log B⌉₊ with hLc
  refine ⟨3 + card + (1 + δ) * (Lc + D), ?_⟩
  intro H P n e hH hdeg hcoeff hn
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hCexp : (3 + card + (1 + δ) * Lc : ℝ) ≤ ((3 + card + (1 + δ) * (Lc + D) : ℕ) : ℝ) := by
    push_cast; nlinarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ), (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hHC : (1 + D + D * δ : ℝ) ≤ ((3 + card + (1 + δ) * (Lc + D) : ℕ) : ℝ) := by
    push_cast; nlinarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ), (Nat.cast_nonneg Lc : (0 : ℝ) ≤ Lc),
      (Nat.cast_nonneg card : (0 : ℝ) ≤ card)]
  have he2δ : (e.2 : ℕ) < δ := e.2.isLt
  set Q : MvPolynomial Bool (𝓞 K) := ∑ μ ∈ P.support,
    C (P.coeff μ) * X false ^ (μ false + (e.1 : ℕ)) * R (μ true + (e.2 : ℕ)) with hQ
  have hP : P * (X false ^ (e.1 : ℕ) * X true ^ (e.2 : ℕ)) = ∑ μ ∈ P.support,
      C (P.coeff μ) * X false ^ (μ false + (e.1 : ℕ)) * X true ^ (μ true + (e.2 : ℕ)) := by
    conv_lhs => rw [P.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [bivariate_monomial_eq_C_mul_X_pow]; ring
  have hdvd : f ∣ P * (X false ^ (e.1 : ℕ) * X true ^ (e.2 : ℕ)) - Q := by
    rw [hP, hQ, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun μ _ => ?_
    have : C (P.coeff μ) * X false ^ (μ false + (e.1 : ℕ)) * X true ^ (μ true + (e.2 : ℕ)) -
        C (P.coeff μ) * X false ^ (μ false + (e.1 : ℕ)) * R (μ true + (e.2 : ℕ)) =
        C (P.coeff μ) * X false ^ (μ false + (e.1 : ℕ)) *
          (X true ^ (μ true + (e.2 : ℕ)) - R (μ true + (e.2 : ℕ))) := by ring
    rw [this]; exact Dvd.dvd.mul_left (hR _).1 _
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by
      have := mul_nonneg (Nat.cast_nonneg (3 + card + (1 + δ) * (Lc + D)) : (0 : ℝ) ≤ _) hH0
      have := (Nat.cast_nonneg (e.1 : ℕ) : (0 : ℝ) ≤ _)
      push_cast at *; linarith
    exact_mod_cast this
  have hterm : ∀ μ ∈ P.support, μ false + (e.1 : ℕ) + D * (μ true + (e.2 : ℕ)) < n := by
    intro μ hμ
    have h1 : ((μ false : ℕ) : ℝ) + (μ true : ℕ) ≤ H :=
      le_trans (by exact_mod_cast bivariate_exponent_sum_le_totalDegree hμ) hdeg
    have h2 : ((e.2 : ℕ) : ℝ) ≤ δ := by exact_mod_cast he2δ.le
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have a := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + D)
    have b := mul_le_mul_of_nonneg_left h2 hD0
    have c := mul_le_mul_of_nonneg_left hH (mul_nonneg hD0 hδ0)
    have d := mul_le_mul_of_nonneg_right hHC hH0
    have e0 := mul_nonneg hD0 (Nat.cast_nonneg (μ false) : (0 : ℝ) ≤ (μ false : ℕ))
    have e1 := (Nat.cast_nonneg (μ true) : (0 : ℝ) ≤ (μ true : ℕ))
    have : ((μ false + (e.1 : ℕ) + D * (μ true + (e.2 : ℕ)) : ℕ) : ℝ) < n := by
      push_cast; linarith
    exact_mod_cast this
  have hdegT : Q.degreeOf true < δ := by
    refine lt_of_le_of_lt (degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le h)]
    intro μ _
    exact lt_of_le_of_lt (degreeOf_C_mul_X_pow_mul_le _ _ _).1 (hR _).2.1
  have hdegF : Q.degreeOf false < n := by
    refine lt_of_le_of_lt (degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le hn0)]
    intro μ hμ
    refine lt_of_le_of_lt ((degreeOf_C_mul_X_pow_mul_le _ _ _).2.trans ?_) (hterm μ hμ)
    have := (hR (μ true + (e.2 : ℕ))).2.2.1
    omega
  have hdegQ : ∀ m ∈ Q.support, m false < n ∧ m true < δ := fun m hm =>
    ⟨lt_of_le_of_lt (monomial_le_degreeOf false hm) hdegF,
      lt_of_le_of_lt (monomial_le_degreeOf true hm) hdegT⟩
  let φ : Fin n × Fin δ → (Bool →₀ ℕ) := fun e' =>
    Finsupp.single false (e'.1 : ℕ) + Finsupp.single true (e'.2 : ℕ)
  have hφf : ∀ e', φ e' false = e'.1 := by intro e'; simp [φ]
  have hφt : ∀ e', φ e' true = e'.2 := by intro e'; simp [φ]
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h1 := hφf a
    have h2 := hφt a
    rw [hab, hφf] at h1
    rw [hab, hφt] at h2
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
  have hsum : ∑ e' : Fin n × Fin δ, C (Q.coeff (φ e')) * (X false ^ (e'.1 : ℕ) * X true ^ (e'.2 : ℕ))
      = Q := by
    have hterm' : ∀ e' : Fin n × Fin δ, C (Q.coeff (φ e')) * (X false ^ (e'.1 : ℕ) *
        X true ^ (e'.2 : ℕ)) = monomial (φ e') (Q.coeff (φ e')) := by
      intro e'; rw [bivariate_monomial_eq_C_mul_X_pow, hφf, hφt, mul_assoc]
    rw [Finset.sum_congr rfl fun e' _ => hterm' e']
    rw [show (∑ e' : Fin n × Fin δ, monomial (φ e') (Q.coeff (φ e'))) =
        ∑ m ∈ Finset.univ.image φ, monomial m (Q.coeff m) from
        (Finset.sum_image (f := fun m => monomial m (Q.coeff m)) (s := Finset.univ) (g := φ)
          (fun a _ b _ hab => hφinj hab)).symm]
    conv_rhs => rw [Q.as_sum]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      obtain ⟨h1, h2⟩ := hdegQ m hm
      refine Finset.mem_image.mpr ⟨(⟨m false, h1⟩, ⟨m true, h2⟩), Finset.mem_univ _, ?_⟩
      ext b; cases b
      · exact hφf _
      · exact hφt _
    · intro m _ hm
      rw [MvPolynomial.mem_support_iff, not_not] at hm
      rw [hm, monomial_zero]
  have hwP : ∀ μ, integerSize (P.coeff μ) ≤ card * Real.exp H := by
    intro μ
    calc integerSize (P.coeff μ) ≤ ∑ _σ : K →+* ℂ, Real.exp H :=
          Finset.sum_le_sum fun σ _ => hcoeff μ σ
      _ = card * Real.exp H := by simp [Finset.sum_const, Finset.card_univ, hcard]
  have hsupp : (P.support.card : ℝ) ≤ Real.exp H ^ 2 := by
    refine (bivariate_card_support_le_sq P).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    linarith [Real.add_one_le_exp H]
  have hcardH : (card : ℝ) * Real.exp H ≤ Real.exp (card * H) * Real.exp H := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos H).le
    nlinarith [Real.add_one_le_exp ((card : ℝ) * H),
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg card : (0 : ℝ) ≤ card)]
  have hBpos : 0 < B := by linarith
  have hL0 : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hBpow : B ^ (P.totalDegree + δ) ≤ Real.exp ((1 + δ) * Lc * H) := by
    rw [← Real.exp_log hBpos, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hLc' : Real.log B ≤ Lc := Nat.le_ceil _
    have hdH : ((P.totalDegree + δ : ℕ) : ℝ) ≤ (1 + δ) * H := by
      push_cast
      nlinarith [hdeg, mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
    calc ((P.totalDegree + δ : ℕ) : ℝ) * Real.log B ≤ ((1 + δ) * H) * Real.log B :=
          mul_le_mul_of_nonneg_right hdH hL0
      _ ≤ ((1 + δ) * H) * Lc := mul_le_mul_of_nonneg_left hLc' (mul_nonneg (by positivity) hH0)
      _ = (1 + δ) * Lc * H := by ring
  have hNQ : bivariatePolynomialSize Q ≤ Real.exp (((3 + card + (1 + δ) * (Lc + D) : ℕ) : ℝ) * H) := by
    calc bivariatePolynomialSize Q ≤ ∑ μ ∈ P.support, bivariatePolynomialSize (C (P.coeff μ) * X false ^ (μ false + (e.1 : ℕ)) *
            R (μ true + (e.2 : ℕ))) := bivariatePolynomialSize_sum_le _ _
      _ ≤ ∑ μ ∈ P.support, ((card : ℝ) * Real.exp H) * B ^ (P.totalDegree + δ) := by
          refine Finset.sum_le_sum fun μ hμ => (bivariatePolynomialSize_mul_le _ _).trans ?_
          rw [C_mul_X_pow_eq_monomial, bivariatePolynomialSize_monomial]
          refine mul_le_mul (hwP μ) (((hR _).2.2.2).trans (pow_le_pow_right₀ hB1 ?_))
            (bivariatePolynomialSize_nonneg _) (by positivity)
          have := bivariate_exponent_sum_le_totalDegree hμ
          omega
      _ = (P.support.card : ℝ) * ((card : ℝ) * Real.exp H) * B ^ (P.totalDegree + δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Real.exp H ^ 2 * (Real.exp (card * H) * Real.exp H) * Real.exp ((1 + δ) * Lc * H) :=
          mul_le_mul (mul_le_mul hsupp hcardH (by positivity) (by positivity)) hBpow
            (pow_nonneg hBpos.le _) (by positivity)
      _ = Real.exp ((3 + card + (1 + δ) * Lc) * H) := by
          rw [← Real.exp_nat_mul]
          simp only [← Real.exp_add]
          congr 1; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCexp hH0)
  refine ⟨fun e' => Q.coeff (φ e'), ?_, ?_⟩
  · beta_reduce
    rw [hsum]; exact hdvd
  · intro e' σ
    exact (norm_embedding_le_integerSize _ σ).trans ((integerSize_coeff_le Q _).trans hNQ)

end MumfordTateTateForms.LU
