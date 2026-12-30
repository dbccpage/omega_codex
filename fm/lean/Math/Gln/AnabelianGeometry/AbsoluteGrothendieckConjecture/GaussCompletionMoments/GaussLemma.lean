import Mathlib

open MvPolynomial

noncomputable section

section Gauss

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def mvGaussNorm {n : ℕ} (P : MvPolynomial (Fin n) K) : ℝ :=
  ((P.support.sup fun m => ‖P.coeff m‖₊ : NNReal) : ℝ)

theorem mvGaussNorm_nonneg {n : ℕ} (P : MvPolynomial (Fin n) K) : 0 ≤ mvGaussNorm P :=
  NNReal.coe_nonneg _

theorem norm_coeff_le_mvGaussNorm {n : ℕ} (P : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) :
    ‖P.coeff m‖ ≤ mvGaussNorm P := by
  by_cases h : m ∈ P.support
  · have : ‖P.coeff m‖₊ ≤ P.support.sup fun m => ‖P.coeff m‖₊ :=
      Finset.le_sup (f := fun m => ‖P.coeff m‖₊) h
    exact_mod_cast this
  · rw [MvPolynomial.notMem_support_iff.mp h, norm_zero]
    exact mvGaussNorm_nonneg P

theorem mvGaussNorm_le {n : ℕ} {P : MvPolynomial (Fin n) K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ‖P.coeff m‖ ≤ C) : mvGaussNorm P ≤ C := by
  have : (P.support.sup fun m => ‖P.coeff m‖₊) ≤ (⟨C, hC⟩ : NNReal) :=
    Finset.sup_le fun m _ => NNReal.coe_le_coe.mp (h m)
  exact NNReal.coe_le_coe.mpr this

theorem mvGaussNorm_eq_zero_iff {n : ℕ} (P : MvPolynomial (Fin n) K) : mvGaussNorm P = 0 ↔ P = 0 := by
  constructor
  · intro h
    ext m
    have hm := norm_coeff_le_mvGaussNorm P m
    rw [h] at hm
    simpa using norm_le_zero_iff.mp hm
  · rintro rfl
    simp [mvGaussNorm]

theorem mvGaussNorm_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) K} (hP : P ≠ 0) : mvGaussNorm P ≠ 0 :=
  fun h => hP ((mvGaussNorm_eq_zero_iff P).mp h)

theorem mvGaussNorm_add_le {n : ℕ} (P Q : MvPolynomial (Fin n) K) :
    mvGaussNorm (P + Q) ≤ max (mvGaussNorm P) (mvGaussNorm Q) :=
  mvGaussNorm_le (le_max_of_le_left (mvGaussNorm_nonneg P)) fun m => by
    rw [MvPolynomial.coeff_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (norm_coeff_le_mvGaussNorm P m) (norm_coeff_le_mvGaussNorm Q m))

theorem mvGaussNorm_fin_zero (P : MvPolynomial (Fin 0) K) : mvGaussNorm P = ‖P.coeff 0‖ := by
  apply le_antisymm
  · refine mvGaussNorm_le (norm_nonneg _) fun m => ?_
    have hm : m = 0 := Finsupp.ext fun i => Fin.elim0 i
    rw [hm]
  · exact norm_coeff_le_mvGaussNorm P 0

theorem mvGaussNorm_mul_fin_zero (P Q : MvPolynomial (Fin 0) K) :
    mvGaussNorm (P * Q) = mvGaussNorm P * mvGaussNorm Q := by
  rw [mvGaussNorm_fin_zero, mvGaussNorm_fin_zero, mvGaussNorm_fin_zero]
  have h : ∀ R : MvPolynomial (Fin 0) K, R.coeff 0 = constantCoeff R := fun R => by
    rw [MvPolynomial.constantCoeff_eq]
  rw [h, h, h, map_mul, norm_mul]

def mvGaussAbsValue (n : ℕ)
    (hmul : ∀ P Q : MvPolynomial (Fin n) K, mvGaussNorm (P * Q) = mvGaussNorm P * mvGaussNorm Q) :
    AbsoluteValue (MvPolynomial (Fin n) K) ℝ where
  toFun := mvGaussNorm
  map_mul' := hmul
  nonneg' := mvGaussNorm_nonneg
  eq_zero' := mvGaussNorm_eq_zero_iff
  add_le' P Q :=
    (mvGaussNorm_add_le P Q).trans (max_le_add_of_nonneg (mvGaussNorm_nonneg P) (mvGaussNorm_nonneg Q))

theorem mvGaussAbsValue_apply (n : ℕ)
    (hmul : ∀ P Q : MvPolynomial (Fin n) K, mvGaussNorm (P * Q) = mvGaussNorm P * mvGaussNorm Q)
    (P : MvPolynomial (Fin n) K) : mvGaussAbsValue n hmul P = mvGaussNorm P := rfl

theorem isNonarchimedean_mvGaussAbsValue (n : ℕ)
    (hmul : ∀ P Q : MvPolynomial (Fin n) K, mvGaussNorm (P * Q) = mvGaussNorm P * mvGaussNorm Q) :
    IsNonarchimedean (mvGaussAbsValue n hmul) :=
  fun P Q => mvGaussNorm_add_le P Q

theorem mvGaussNorm_succ (n : ℕ)
    (hmul : ∀ P Q : MvPolynomial (Fin n) K, mvGaussNorm (P * Q) = mvGaussNorm P * mvGaussNorm Q)
    (P : MvPolynomial (Fin (n + 1)) K) :
    mvGaussNorm P = (finSuccEquiv K n P).gaussNorm (mvGaussAbsValue n hmul) 1 := by
  apply le_antisymm
  · refine mvGaussNorm_le (Polynomial.gaussNorm_nonneg (v := mvGaussAbsValue n hmul) (c := 1)
      (p := finSuccEquiv K n P) zero_le_one) fun m => ?_
    have h1 : P.coeff m = ((finSuccEquiv K n P).coeff (m 0)).coeff (Finsupp.tail m) := by
      rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    rw [h1]
    refine (norm_coeff_le_mvGaussNorm _ _).trans ?_
    have h2 := Polynomial.le_gaussNorm (v := mvGaussAbsValue n hmul) (c := 1)
      (p := finSuccEquiv K n P) (hc := zero_le_one) (i := m 0)
    rwa [one_pow, mul_one, mvGaussAbsValue_apply] at h2
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := mvGaussAbsValue n hmul) (c := 1)
      (p := finSuccEquiv K n P)
    rw [hi, one_pow, mul_one, mvGaussAbsValue_apply]
    exact mvGaussNorm_le (mvGaussNorm_nonneg P) fun m => by
      rw [finSuccEquiv_coeff_coeff]
      exact norm_coeff_le_mvGaussNorm P _

theorem mvGaussNorm_mul : ∀ (n : ℕ) (P Q : MvPolynomial (Fin n) K),
    mvGaussNorm (P * Q) = mvGaussNorm P * mvGaussNorm Q
  | 0, P, Q => mvGaussNorm_mul_fin_zero P Q
  | n + 1, P, Q => by
    have hmul := mvGaussNorm_mul n
    rw [mvGaussNorm_succ n hmul, mvGaussNorm_succ n hmul P, mvGaussNorm_succ n hmul Q, map_mul]
    exact Polynomial.gaussNorm_mul (c := 1) (hna := isNonarchimedean_mvGaussAbsValue n hmul) (hc := one_pos) _ _

end Gauss

section Frac

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem exists_mul_algebraMap_eq_of_fractionRing {n : ℕ} (z : FractionRing (MvPolynomial (Fin n) K)) :
    ∃ a b : MvPolynomial (Fin n) K, b ≠ 0 ∧ z * algebraMap _ _ b = algebraMap _ _ a := by
  obtain ⟨x, hx⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) z
  exact ⟨x.1, x.2, nonZeroDivisors.coe_ne_zero x.2, hx⟩

theorem algebraMap_fractionRing_mvPolynomial_ne_zero {n : ℕ} {b : MvPolynomial (Fin n) K} (hb : b ≠ 0) :
    algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) b ≠ 0 := fun h =>
  hb (IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
    (by rw [h, map_zero]))

def mvGaussFractionValue {n : ℕ} (z : FractionRing (MvPolynomial (Fin n) K)) : ℝ :=
  mvGaussNorm (IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) z).choose.1 /
    mvGaussNorm ((IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) z).choose.2 :
      MvPolynomial (Fin n) K)

theorem mvGaussFractionValue_eq {n : ℕ} (z : FractionRing (MvPolynomial (Fin n) K))
    (a b : MvPolynomial (Fin n) K) (hb : b ≠ 0)
    (h : z * algebraMap _ _ b = algebraMap _ _ a) : mvGaussFractionValue z = mvGaussNorm a / mvGaussNorm b := by
  unfold mvGaussFractionValue
  have hx := (IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) z).choose_spec
  generalize (IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) z).choose = x at hx ⊢
  have hx2 : (x.2 : MvPolynomial (Fin n) K) ≠ 0 := nonZeroDivisors.coe_ne_zero x.2
  have key : a * (x.2 : MvPolynomial (Fin n) K) = x.1 * b := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K))
    rw [map_mul, map_mul, ← h, ← hx]
    ring
  have hk := congrArg mvGaussNorm key
  rw [mvGaussNorm_mul, mvGaussNorm_mul] at hk
  rw [div_eq_div_iff (mvGaussNorm_ne_zero hx2) (mvGaussNorm_ne_zero hb)]
  exact hk.symm

theorem mvGaussFractionValue_nonneg {n : ℕ} (z : FractionRing (MvPolynomial (Fin n) K)) : 0 ≤ mvGaussFractionValue z :=
  div_nonneg (mvGaussNorm_nonneg _) (mvGaussNorm_nonneg _)

theorem mvGaussFractionValue_mul {n : ℕ} (z w : FractionRing (MvPolynomial (Fin n) K)) :
    mvGaussFractionValue (z * w) = mvGaussFractionValue z * mvGaussFractionValue w := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing z
  obtain ⟨a', b', hb', h'⟩ := exists_mul_algebraMap_eq_of_fractionRing w
  rw [mvGaussFractionValue_eq z a b hb h, mvGaussFractionValue_eq w a' b' hb' h',
    mvGaussFractionValue_eq (z * w) (a * a') (b * b') (mul_ne_zero hb hb')
      (by rw [map_mul, map_mul, ← h, ← h']; ring),
    mvGaussNorm_mul, mvGaussNorm_mul, mul_div_mul_comm]

theorem mvGaussFractionValue_eq_zero_iff {n : ℕ} (z : FractionRing (MvPolynomial (Fin n) K)) :
    mvGaussFractionValue z = 0 ↔ z = 0 := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing z
  rw [mvGaussFractionValue_eq z a b hb h, div_eq_zero_iff, mvGaussNorm_eq_zero_iff, mvGaussNorm_eq_zero_iff]
  constructor
  · rintro (rfl | rfl)
    · rw [map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (algebraMap_fractionRing_mvPolynomial_ne_zero hb)
    · exact absurd rfl hb
  · rintro rfl
    left
    apply IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K))
    rw [← h, zero_mul, map_zero]

theorem mvGaussFractionValue_add_le {n : ℕ} (z w : FractionRing (MvPolynomial (Fin n) K)) :
    mvGaussFractionValue (z + w) ≤ max (mvGaussFractionValue z) (mvGaussFractionValue w) := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing z
  obtain ⟨a', b', hb', h'⟩ := exists_mul_algebraMap_eq_of_fractionRing w
  have hgb := mvGaussNorm_ne_zero hb
  have hgb' := mvGaussNorm_ne_zero hb'
  have hpos : 0 < mvGaussNorm b * mvGaussNorm b' :=
    mul_pos ((mvGaussNorm_nonneg b).lt_of_ne' hgb) ((mvGaussNorm_nonneg b').lt_of_ne' hgb')
  have hsum : (z + w) * algebraMap _ _ (b * b') = algebraMap _ _ (a * b' + a' * b) := by
    simp only [map_add, map_mul]
    rw [← h, ← h']
    ring
  rw [mvGaussFractionValue_eq z a b hb h, mvGaussFractionValue_eq w a' b' hb' h',
    mvGaussFractionValue_eq (z + w) (a * b' + a' * b) (b * b') (mul_ne_zero hb hb') hsum,
    mvGaussNorm_mul _ b b', div_le_iff₀ hpos, max_mul_of_nonneg _ _ hpos.le]
  have e1 : mvGaussNorm a / mvGaussNorm b * (mvGaussNorm b * mvGaussNorm b') = mvGaussNorm a * mvGaussNorm b' := by
    rw [← mul_assoc, div_mul_cancel₀ _ hgb]
  have e2 : mvGaussNorm a' / mvGaussNorm b' * (mvGaussNorm b * mvGaussNorm b') = mvGaussNorm a' * mvGaussNorm b := by
    rw [mul_comm (mvGaussNorm b), ← mul_assoc, div_mul_cancel₀ _ hgb']
  rw [e1, e2, ← mvGaussNorm_mul _ a b', ← mvGaussNorm_mul _ a' b]
  exact mvGaussNorm_add_le _ _

variable (K) in
def mvGaussFractionAbs (n : ℕ) : AbsoluteValue (FractionRing (MvPolynomial (Fin n) K)) ℝ where
  toFun := mvGaussFractionValue
  map_mul' := mvGaussFractionValue_mul
  nonneg' := mvGaussFractionValue_nonneg
  eq_zero' := mvGaussFractionValue_eq_zero_iff
  add_le' z w :=
    (mvGaussFractionValue_add_le z w).trans (max_le_add_of_nonneg (mvGaussFractionValue_nonneg z) (mvGaussFractionValue_nonneg w))

end Frac

theorem exists_absoluteValue_extending_gauss_norm (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) :
    ∃ v : AbsoluteValue (FractionRing (MvPolynomial (Fin (d + 1)) K)) ℝ,
      IsNonarchimedean (v : FractionRing (MvPolynomial (Fin (d + 1)) K) → ℝ) ∧
      ∀ p q : MvPolynomial (Fin (d + 1)) K, q ≠ 0 →
        v (algebraMap _ (FractionRing (MvPolynomial (Fin (d + 1)) K)) p /
            algebraMap _ (FractionRing (MvPolynomial (Fin (d + 1)) K)) q) =
          ((p.support.sup fun m => ‖p.coeff m‖₊ : NNReal) : ℝ) /
            ((q.support.sup fun m => ‖q.coeff m‖₊ : NNReal) : ℝ) := by
  refine ⟨mvGaussFractionAbs K (d + 1), fun z w => mvGaussFractionValue_add_le z w, fun p q hq => ?_⟩
  exact mvGaussFractionValue_eq _ p q hq (div_mul_cancel₀ _ (algebraMap_fractionRing_mvPolynomial_ne_zero hq))

end
