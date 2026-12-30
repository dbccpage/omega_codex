import Mathlib

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG

section
variable {V : Type}

def MvPolynomialL1Norm (P : MvPolynomial V ℤ) : ℤ := ∑ μ ∈ P.support, |P.coeff μ|

theorem mvPolynomialL1Norm_nonneg (P : MvPolynomial V ℤ) : 0 ≤ MvPolynomialL1Norm P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mvPolynomialL1Norm_eq_sum (P : MvPolynomial V ℤ) {S : Finset (V →₀ ℕ)} (h : P.support ⊆ S) :
    MvPolynomialL1Norm P = ∑ μ ∈ S, |P.coeff μ| :=
  Finset.sum_subset h fun μ _ hμ => by rw [MvPolynomial.notMem_support_iff.1 hμ, abs_zero]

theorem mvPolynomialL1Norm_add_le (P Q : MvPolynomial V ℤ) : MvPolynomialL1Norm (P + Q) ≤ MvPolynomialL1Norm P + MvPolynomialL1Norm Q := by
  classical
  rw [mvPolynomialL1Norm_eq_sum (P + Q) support_add, mvPolynomialL1Norm_eq_sum P Finset.subset_union_left,
    mvPolynomialL1Norm_eq_sum Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _

theorem mvPolynomialL1Norm_neg (P : MvPolynomial V ℤ) : MvPolynomialL1Norm (-P) = MvPolynomialL1Norm P := by
  simp [MvPolynomialL1Norm, support_neg]

theorem mvPolynomialL1Norm_sub_le (P Q : MvPolynomial V ℤ) : MvPolynomialL1Norm (P - Q) ≤ MvPolynomialL1Norm P + MvPolynomialL1Norm Q := by
  rw [sub_eq_add_neg, ← mvPolynomialL1Norm_neg Q]; exact mvPolynomialL1Norm_add_le _ _

theorem mvPolynomialL1Norm_sum_le {α : Type} (s : Finset α) (f : α → MvPolynomial V ℤ) :
    MvPolynomialL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, MvPolynomialL1Norm (f i) := by
  classical
  refine Finset.induction_on s (by simp [MvPolynomialL1Norm]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (mvPolynomialL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem mvPolynomialL1Norm_monomial (s : V →₀ ℕ) (c : ℤ) : MvPolynomialL1Norm (monomial s c) = |c| := by
  classical
  by_cases hc : c = 0
  · simp [MvPolynomialL1Norm, hc]
  · rw [MvPolynomialL1Norm, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem mvPolynomialL1Norm_C (c : ℤ) : MvPolynomialL1Norm (C c : MvPolynomial V ℤ) = |c| := by
  rw [C_apply]; exact mvPolynomialL1Norm_monomial _ _

theorem mvPolynomialL1Norm_X (v : V) : MvPolynomialL1Norm (X v : MvPolynomial V ℤ) = 1 := by
  rw [X, mvPolynomialL1Norm_monomial]; rfl

theorem mvPolynomialL1Norm_mul_le (P Q : MvPolynomial V ℤ) : MvPolynomialL1Norm (P * Q) ≤ MvPolynomialL1Norm P * MvPolynomialL1Norm Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (mvPolynomialL1Norm_sum_le _ _).trans ?_
  rw [MvPolynomialL1Norm, MvPolynomialL1Norm, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun s _ => (mvPolynomialL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [monomial_mul_monomial, mvPolynomialL1Norm_monomial, abs_mul]

theorem mvPolynomialL1Norm_pow_le (P : MvPolynomial V ℤ) (n : ℕ) : MvPolynomialL1Norm (P ^ n) ≤ MvPolynomialL1Norm P ^ n := by
  induction n with
  | zero => simpa using (mvPolynomialL1Norm_C (V := V) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mvPolynomialL1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (mvPolynomialL1Norm_nonneg _))

theorem mvPolynomialL1Norm_prod_le {α : Type} (s : Finset α) (f : α → MvPolynomial V ℤ) :
    MvPolynomialL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, MvPolynomialL1Norm (f i) := by
  classical
  refine Finset.induction_on s (by simpa using (mvPolynomialL1Norm_C (V := V) 1).le) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (mvPolynomialL1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (mvPolynomialL1Norm_nonneg _))

theorem mvPolynomialL1Norm_smul_le (r : ℤ) (P : MvPolynomial V ℤ) : MvPolynomialL1Norm (r • P) ≤ |r| * MvPolynomialL1Norm P := by
  rw [smul_eq_C_mul]; exact (mvPolynomialL1Norm_mul_le _ _).trans (by rw [mvPolynomialL1Norm_C])

def MonomialWeightLe (w : V → ℕ) (b : ℕ) (P : MvPolynomial V ℤ) : Prop := ∀ s ∈ P.support, Finsupp.weight w s ≤ b

variable {w : V → ℕ}

theorem finsupp_weight_single_one (v : V) : Finsupp.weight w (Finsupp.single v 1) = w v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem monomialWeightLe_mono {b c : ℕ} {P : MvPolynomial V ℤ} (h : b ≤ c) (hP : MonomialWeightLe w b P) :
    MonomialWeightLe w c P := fun s hs => (hP s hs).trans h

theorem monomialWeightLe_zero (b : ℕ) : MonomialWeightLe w b (0 : MvPolynomial V ℤ) := by
  intro s hs; simp at hs

theorem monomialWeightLe_add {b : ℕ} {P Q : MvPolynomial V ℤ} (hP : MonomialWeightLe w b P) (hQ : MonomialWeightLe w b Q) :
    MonomialWeightLe w b (P + Q) := by
  classical
  intro s hs
  rcases Finset.mem_union.1 (support_add hs) with h | h
  exacts [hP s h, hQ s h]

theorem monomialWeightLe_neg {b : ℕ} {P : MvPolynomial V ℤ} (hP : MonomialWeightLe w b P) : MonomialWeightLe w b (-P) := by
  intro s hs; rw [support_neg] at hs; exact hP s hs

theorem monomialWeightLe_sub {b : ℕ} {P Q : MvPolynomial V ℤ} (hP : MonomialWeightLe w b P) (hQ : MonomialWeightLe w b Q) :
    MonomialWeightLe w b (P - Q) := by
  rw [sub_eq_add_neg]; exact monomialWeightLe_add hP (monomialWeightLe_neg hQ)

theorem monomialWeightLe_mul {b c : ℕ} {P Q : MvPolynomial V ℤ} (hP : MonomialWeightLe w b P) (hQ : MonomialWeightLe w c Q) :
    MonomialWeightLe w (b + c) (P * Q) := by
  classical
  intro s hs
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul P Q hs)
  rw [map_add]; exact add_le_add (hP x hx) (hQ y hy)

theorem monomialWeightLe_monomial (s : V →₀ ℕ) (c : ℤ) : MonomialWeightLe w (Finsupp.weight w s) (monomial s c) := by
  intro t ht; rw [Finset.mem_singleton.1 (support_monomial_subset ht)]

theorem monomialWeightLe_C (c : ℤ) : MonomialWeightLe w 0 (C c : MvPolynomial V ℤ) := by
  simpa [C_apply] using monomialWeightLe_monomial (w := w) 0 c

theorem monomialWeightLe_X (v : V) : MonomialWeightLe w (w v) (X v : MvPolynomial V ℤ) := by
  simpa [X, finsupp_weight_single_one] using monomialWeightLe_monomial (w := w) (Finsupp.single v 1) 1

theorem monomialWeightLe_pow {b : ℕ} {P : MvPolynomial V ℤ} (hP : MonomialWeightLe w b P) (n : ℕ) :
    MonomialWeightLe w (n * b) (P ^ n) := by
  induction n with
  | zero => simpa using monomialWeightLe_C (w := w) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact monomialWeightLe_mul ih hP

theorem monomialWeightLe_prod {α : Type} (s : Finset α) (f : α → MvPolynomial V ℤ) (b : α → ℕ)
    (h : ∀ i ∈ s, MonomialWeightLe w (b i) (f i)) : MonomialWeightLe w (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using monomialWeightLe_C (w := w) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact monomialWeightLe_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem monomialWeightLe_sum {α : Type} (s : Finset α) (f : α → MvPolynomial V ℤ) {b : ℕ}
    (h : ∀ i ∈ s, MonomialWeightLe w b (f i)) : MonomialWeightLe w b (∑ i ∈ s, f i) := by
  classical
  intro t ht
  obtain ⟨i, hi, h1⟩ := Finset.mem_biUnion.1 (support_sum ht)
  exact h i hi t h1

theorem exists_of_mem_support_mkDerivation (f : V → MvPolynomial V ℤ) (P : MvPolynomial V ℤ) (s' : V →₀ ℕ)
    (hs' : s' ∈ (mkDerivation ℤ f P).support) :
    ∃ s ∈ P.support, ∃ v, s v ≠ 0 ∧ ∃ t ∈ (f v).support, s' = s - Finsupp.single v 1 + t := by
  classical
  rw [P.as_sum, map_sum] at hs'
  obtain ⟨s, hs, h1⟩ := Finset.mem_biUnion.1 (support_sum hs')
  rw [mkDerivation_monomial, Finsupp.sum] at h1
  obtain ⟨v, hv, h3⟩ := Finset.mem_biUnion.1 (support_sum (support_smul h1))
  rw [smul_eq_mul] at h3
  obtain ⟨x, hx, t, ht, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h3)
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  exact ⟨s, hs, v, Finsupp.mem_support_iff.1 hv, t, ht, rfl⟩

theorem weight_sub_single_add₂ (s : V →₀ ℕ) (v : V) (hv : s v ≠ 0) :
    Finsupp.weight w (s - Finsupp.single v 1) + w v = Finsupp.weight w s := by
  conv_rhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hv))]
  rw [map_add, finsupp_weight_single_one]

theorem isWeightedHomogeneous_mkDerivation (f : V → MvPolynomial V ℤ) (hf : ∀ v, IsWeightedHomogeneous w (f v) (w v))
    {P : MvPolynomial V ℤ} {n : ℕ} (hP : IsWeightedHomogeneous w P n) :
    IsWeightedHomogeneous w (mkDerivation ℤ f P) n := by
  intro s' hs'
  obtain ⟨s, hs, v, hv, t, ht, rfl⟩ := exists_of_mem_support_mkDerivation f P s' (mem_support_iff.2 hs')
  rw [map_add, hf v (mem_support_iff.1 ht), weight_sub_single_add₂ s v hv]
  exact hP (mem_support_iff.1 hs)

theorem monomialWeightLe_mkDerivation (f : V → MvPolynomial V ℤ) {c : ℕ} (hf : ∀ v, MonomialWeightLe w (w v + c) (f v))
    {P : MvPolynomial V ℤ} {b : ℕ} (hP : MonomialWeightLe w b P) : MonomialWeightLe w (b + c) (mkDerivation ℤ f P) := by
  intro s' hs'
  obtain ⟨s, hs, v, hv, t, ht, rfl⟩ := exists_of_mem_support_mkDerivation f P s' hs'
  have h1 := hf v t ht
  have h2 := hP s hs
  have h3 := weight_sub_single_add₂ (w := w) s v hv
  rw [map_add]; omega

theorem intCast_weight_one_eq_sum (s : V →₀ ℕ) : (Finsupp.weight (1 : V → ℕ) s : ℤ) = ∑ v ∈ s.support, (s v : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum]; push_cast; simp

theorem mvPolynomialL1Norm_mkDerivation_le (f : V → MvPolynomial V ℤ) (hf : ∀ v, MvPolynomialL1Norm (f v) ≤ 1)
    {P : MvPolynomial V ℤ} {b : ℕ} (hP : MonomialWeightLe 1 b P) :
    MvPolynomialL1Norm (mkDerivation ℤ f P) ≤ b * MvPolynomialL1Norm P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (mvPolynomialL1Norm_sum_le _ _).trans ?_
  rw [MvPolynomialL1Norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [mkDerivation_monomial, Finsupp.sum, Finset.smul_sum]
  refine (mvPolynomialL1Norm_sum_le _ _).trans ?_
  have h1 : ∀ v ∈ s.support, MvPolynomialL1Norm (P.coeff s • (monomial (s - Finsupp.single v 1) (s v : ℤ) • f v)) ≤
      |P.coeff s| * (s v : ℤ) := by
    intro v _
    refine (mvPolynomialL1Norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [smul_eq_mul]
    refine (mvPolynomialL1Norm_mul_le _ _).trans ?_
    rw [mvPolynomialL1Norm_monomial, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hf v)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← intCast_weight_one_eq_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP s hs) (abs_nonneg _)

theorem isWeightedHomogeneous_bind {V' : Type} {w' : V' → ℕ} (ψ : V → MvPolynomial V' ℤ)
    (hψ : ∀ v, IsWeightedHomogeneous w' (ψ v) (w v)) {P : MvPolynomial V ℤ} {n : ℕ}
    (hP : IsWeightedHomogeneous w P n) : IsWeightedHomogeneous w' (bind₁ ψ P) n := by
  classical
  rw [P.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [bind₁_monomial]
  have h2 : IsWeightedHomogeneous w' (∏ i ∈ s.support, ψ i ^ s i) (∑ i ∈ s.support, s i • w i) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ => (hψ i).pow (s i)
  have h3 : (∑ i ∈ s.support, s i • w i) = n := by
    rw [← hP (mem_support_iff.1 hs), Finsupp.weight_apply, Finsupp.sum]
  rw [h3] at h2
  exact h2.C_mul _

theorem monomialWeightLe_bind {V' : Type} {w' : V' → ℕ} (ψ : V → MvPolynomial V' ℤ)
    (hψ : ∀ v, MonomialWeightLe w' (w v) (ψ v)) {P : MvPolynomial V ℤ} {b : ℕ}
    (hP : MonomialWeightLe w b P) : MonomialWeightLe w' b (bind₁ ψ P) := by
  classical
  rw [P.as_sum, map_sum]
  refine monomialWeightLe_sum _ _ fun s hs => ?_
  rw [bind₁_monomial]
  have h2 := monomialWeightLe_mul (monomialWeightLe_C (w := w') (P.coeff s))
    (monomialWeightLe_prod s.support (fun i => ψ i ^ s i) (fun i => s i * w i) fun i _ => monomialWeightLe_pow (hψ i) (s i))
  refine monomialWeightLe_mono ?_ h2
  have h1 := hP s hs
  rw [Finsupp.weight_apply, Finsupp.sum] at h1
  simpa [smul_eq_mul] using h1

theorem mvPolynomialL1Norm_bind_le {V' : Type} (ψ : V → MvPolynomial V' ℤ) (hψ : ∀ v, MvPolynomialL1Norm (ψ v) ≤ 1)
    (P : MvPolynomial V ℤ) : MvPolynomialL1Norm (bind₁ ψ P) ≤ MvPolynomialL1Norm P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (mvPolynomialL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [bind₁_monomial]
  refine (mvPolynomialL1Norm_mul_le _ _).trans ?_
  rw [mvPolynomialL1Norm_C]
  refine mul_le_of_le_one_right (abs_nonneg _) ((mvPolynomialL1Norm_prod_le _ _).trans ?_)
  exact Finset.prod_le_one₀ (fun _ _ => mvPolynomialL1Norm_nonneg _)
    fun i _ => (mvPolynomialL1Norm_pow_le _ _).trans (pow_le_one₀ (mvPolynomialL1Norm_nonneg _) (hψ i))

end

end MumfordTateTateForms.LG
