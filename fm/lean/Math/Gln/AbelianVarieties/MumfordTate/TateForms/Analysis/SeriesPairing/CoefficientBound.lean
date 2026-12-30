import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.LinearSubstitution

open Complex Matrix Fintype Metric
noncomputable section
namespace MumfordTateTateForms.LU
variable {σ ι ε : Type} [Fintype σ] [DecidableEq σ] [Fintype ε]

section lmUp05
variable {κ R : Type} [CommRing R]

def coefficientWeightSum (ν : R → ℝ) (P : MvPolynomial κ R) : ℝ := ∑ m ∈ P.support, ν (P.coeff m)

theorem coefficientWeightSum_eq_sum_of_support_subset (ν : R → ℝ) (h0 : ν 0 = 0) (P : MvPolynomial κ R) {s : Finset (κ →₀ ℕ)}
    (hs : P.support ⊆ s) : coefficientWeightSum ν P = ∑ m ∈ s, ν (P.coeff m) :=
  Finset.sum_subset hs fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, h0]

theorem coefficientWeightSum_nonneg (ν : R → ℝ) (hn : ∀ a, 0 ≤ ν a) (P : MvPolynomial κ R) :
    0 ≤ coefficientWeightSum ν P :=
  Finset.sum_nonneg fun _ _ => hn _

theorem coefficientWeightSum_zero (ν : R → ℝ) : coefficientWeightSum ν (0 : MvPolynomial κ R) = 0 := by
  simp [coefficientWeightSum]

theorem coeff_le_coefficientWeightSum (ν : R → ℝ) (h0 : ν 0 = 0) (hn : ∀ a, 0 ≤ ν a) (P : MvPolynomial κ R)
    (m : κ →₀ ℕ) : ν (P.coeff m) ≤ coefficientWeightSum ν P := by
  classical
  rw [coefficientWeightSum_eq_sum_of_support_subset ν h0 P (Finset.subset_insert m P.support)]
  exact Finset.single_le_sum (fun i _ => hn _) (Finset.mem_insert_self _ _)

theorem coefficientWeightSum_add_le (ν : R → ℝ) (h0 : ν 0 = 0) (ha : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (P Q : MvPolynomial κ R) : coefficientWeightSum ν (P + Q) ≤ coefficientWeightSum ν P + coefficientWeightSum ν Q := by
  classical
  rw [coefficientWeightSum_eq_sum_of_support_subset ν h0 (P + Q) MvPolynomial.support_add,
    coefficientWeightSum_eq_sum_of_support_subset ν h0 P Finset.subset_union_left, coefficientWeightSum_eq_sum_of_support_subset ν h0 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact ha _ _

theorem coefficientWeightSum_sum_le (ν : R → ℝ) (h0 : ν 0 = 0) (ha : ∀ a b, ν (a + b) ≤ ν a + ν b)
    {J : Type} (t : Finset J) (f : J → MvPolynomial κ R) :
    coefficientWeightSum ν (∑ j ∈ t, f j) ≤ ∑ j ∈ t, coefficientWeightSum ν (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [coefficientWeightSum_zero]
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (coefficientWeightSum_add_le ν h0 ha _ _).trans (add_le_add le_rfl ih)

theorem coefficientWeightSum_monomial (ν : R → ℝ) (h0 : ν 0 = 0) (a : κ →₀ ℕ) (r : R) :
    coefficientWeightSum ν (MvPolynomial.monomial a r) = ν r := by
  classical
  rw [coefficientWeightSum_eq_sum_of_support_subset ν h0 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem coefficientWeightSum_mul_le (ν : R → ℝ) (h0 : ν 0 = 0) (ha : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hm : ∀ a b, ν (a * b) ≤ ν a * ν b) (P Q : MvPolynomial κ R) :
    coefficientWeightSum ν (P * Q) ≤ coefficientWeightSum ν P * coefficientWeightSum ν Q := by
  have e : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [e]
  calc _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, ν (P.coeff a) * ν (Q.coeff b) := by
        refine (coefficientWeightSum_sum_le ν h0 ha _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (coefficientWeightSum_sum_le ν h0 ha _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [coefficientWeightSum_monomial ν h0]
        exact hm _ _
    _ = coefficientWeightSum ν P * coefficientWeightSum ν Q := by
        unfold coefficientWeightSum
        rw [Finset.sum_mul_sum]

theorem coefficientWeightSum_one_le (ν : R → ℝ) (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) :
    coefficientWeightSum ν (1 : MvPolynomial κ R) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, coefficientWeightSum_monomial ν h0]
  exact h1

theorem coefficientWeightSum_prod_le (ν : R → ℝ) (h0 : ν 0 = 0) (hn : ∀ a, 0 ≤ ν a)
    (ha : ∀ a b, ν (a + b) ≤ ν a + ν b) (hm : ∀ a b, ν (a * b) ≤ ν a * ν b) (h1 : ν 1 ≤ 1)
    {J : Type} (t : Finset J) (f : J → MvPolynomial κ R) :
    coefficientWeightSum ν (∏ j ∈ t, f j) ≤ ∏ j ∈ t, coefficientWeightSum ν (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using coefficientWeightSum_one_le ν h0 h1
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (coefficientWeightSum_mul_le ν h0 ha hm _ _).trans
      (mul_le_mul_of_nonneg_left ih (coefficientWeightSum_nonneg ν hn _))

theorem coefficientWeightSum_pow_le (ν : R → ℝ) (h0 : ν 0 = 0) (hn : ∀ a, 0 ≤ ν a)
    (ha : ∀ a b, ν (a + b) ≤ ν a + ν b) (hm : ∀ a b, ν (a * b) ≤ ν a * ν b) (h1 : ν 1 ≤ 1)
    (P : MvPolynomial κ R) (k : ℕ) : coefficientWeightSum ν (P ^ k) ≤ coefficientWeightSum ν P ^ k := by
  induction k with
  | zero => simpa using coefficientWeightSum_one_le ν h0 h1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coefficientWeightSum_mul_le ν h0 ha hm _ _).trans
      (mul_le_mul_of_nonneg_right ih (coefficientWeightSum_nonneg ν hn _))

variable {τ S : Type} [CommRing S]

theorem totalDegree_coeff_mul_le_add {P Q : MvPolynomial κ (MvPolynomial τ S)} {a b : ℕ}
    (hP : ∀ m, (P.coeff m).totalDegree ≤ a) (hQ : ∀ m, (Q.coeff m).totalDegree ≤ b) :
    ∀ m, ((P * Q).coeff m).totalDegree ≤ a + b := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul]
  exact MvPolynomial.totalDegree_finsetSum_le fun x _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hP _) (hQ _))

theorem totalDegree_coeff_one_le_zero : ∀ m, ((1 : MvPolynomial κ (MvPolynomial τ S)).coeff m).totalDegree ≤ 0 := by
  classical
  intro m
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_zero]

theorem totalDegree_coeff_pow_le_mul {P : MvPolynomial κ (MvPolynomial τ S)} {a : ℕ}
    (hP : ∀ m, (P.coeff m).totalDegree ≤ a) (k : ℕ) :
    ∀ m, ((P ^ k).coeff m).totalDegree ≤ a * k := by
  induction k with
  | zero => simpa using totalDegree_coeff_one_le_zero (κ := κ) (τ := τ) (S := S)
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one]
    exact totalDegree_coeff_mul_le_add ih hP

theorem totalDegree_coeff_prod_le_sum {J : Type} (t : Finset J) (f : J → MvPolynomial κ (MvPolynomial τ S))
    (d : J → ℕ) (h : ∀ j ∈ t, ∀ m, ((f j).coeff m).totalDegree ≤ d j) :
    ∀ m, ((∏ j ∈ t, f j).coeff m).totalDegree ≤ ∑ j ∈ t, d j := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using totalDegree_coeff_one_le_zero (κ := κ) (τ := τ) (S := S)
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact totalDegree_coeff_mul_le_add (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end lmUp05

def complexCoefficientL1Norm (q : MvPolynomial σ ℂ) : ℝ := coefficientWeightSum (fun c : ℂ => ‖c‖) q

theorem card_support_le_of_totalDegree_le_one (q : MvPolynomial σ ℂ) (hq : q.totalDegree ≤ 1) :
    q.support.card ≤ card σ + 1 := by
  classical
  have hs : q.support ⊆ insert 0 (Finset.univ.image fun i : σ => Finsupp.single i 1) := by
    intro d hd
    have hdeg : Multiset.card (Finsupp.toMultiset d) ≤ 1 := by
      rw [Finsupp.card_toMultiset]
      exact (MvPolynomial.le_totalDegree hd).trans hq
    obtain h | h : Multiset.card (Finsupp.toMultiset d) = 0 ∨
        Multiset.card (Finsupp.toMultiset d) = 1 := by omega
    · have h2 : Finsupp.toMultiset d = Finsupp.toMultiset 0 := by
        rw [Multiset.card_eq_zero.mp h, Finsupp.toMultiset_zero]
      have := congrArg Multiset.toFinsupp h2
      rw [Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp] at this
      rw [this]
      exact Finset.mem_insert_self _ _
    · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp h
      have h2 : Finsupp.toMultiset d = Finsupp.toMultiset (Finsupp.single i 1) := by
        rw [hi, Finsupp.toMultiset_single, one_nsmul]
      have := congrArg Multiset.toFinsupp h2
      rw [Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp] at this
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, this.symm⟩)
  calc q.support.card ≤ (insert 0 (Finset.univ.image fun i : σ => Finsupp.single i 1)).card :=
        Finset.card_le_card hs
    _ ≤ (Finset.univ.image fun i : σ => Finsupp.single i 1).card + 1 := Finset.card_insert_le _ _
    _ ≤ card σ + 1 := Nat.add_le_add_right (Finset.card_image_le.trans Finset.card_univ.le) 1

theorem co_le (g : ι → ε → MvPolynomial σ ℂ) (φ : ι → ε → ι) {H : ℝ} (h1 : 1 ≤ H) (hg : ∀ x e, (g x e).totalDegree ≤ 1 ∧ ∀ d, ‖(g x e).coeff d‖ ≤ H) (m m' : ι →₀ ℕ) (p)
    (e : p = (MvPolynomial.aeval (R := MvPolynomial σ ℂ) (fun x => ∑ e, MvPolynomial.C (g x e) * MvPolynomial.X (φ x e) : ι → MvPolynomial ι (MvPolynomial σ ℂ)) (.monomial m 1)).coeff m') :
    p.totalDegree ≤ m.degree ∧ ∑ d ∈ p.support, ‖p.coeff d‖ ≤ ((card ε + 1) * (card σ + 1) * H) ^ m.degree := by
  classical
  rw [MvPolynomial.aeval_monomial, map_one, one_mul] at e
  simp only [Finsupp.prod] at e
  subst e
  have b0 : complexCoefficientL1Norm (0 : MvPolynomial σ ℂ) = 0 := coefficientWeightSum_zero _
  have bn : ∀ a : MvPolynomial σ ℂ, 0 ≤ complexCoefficientL1Norm a := coefficientWeightSum_nonneg _ fun _ => norm_nonneg _
  have ba : ∀ a b : MvPolynomial σ ℂ, complexCoefficientL1Norm (a + b) ≤ complexCoefficientL1Norm a + complexCoefficientL1Norm b :=
    coefficientWeightSum_add_le _ norm_zero norm_add_le
  have bm : ∀ a b : MvPolynomial σ ℂ, complexCoefficientL1Norm (a * b) ≤ complexCoefficientL1Norm a * complexCoefficientL1Norm b :=
    coefficientWeightSum_mul_le _ norm_zero norm_add_le norm_mul_le
  have b1 : complexCoefficientL1Norm (1 : MvPolynomial σ ℂ) ≤ 1 := coefficientWeightSum_one_le _ norm_zero (le_of_eq norm_one)
  have hLd : ∀ x m'', ((∑ e, MvPolynomial.C (g x e) * MvPolynomial.X (φ x e) :
      MvPolynomial ι (MvPolynomial σ ℂ)).coeff m'').totalDegree ≤ 1 := by
    intro x m''
    rw [MvPolynomial.coeff_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · exact (hg x e).1
    · simp [MvPolynomial.totalDegree_zero]
  have hn1g : ∀ x e, complexCoefficientL1Norm (g x e) ≤ (card σ + 1) * H := by
    intro x e
    unfold complexCoefficientL1Norm coefficientWeightSum
    calc ∑ d ∈ (g x e).support, ‖(g x e).coeff d‖ ≤ ∑ d ∈ (g x e).support, H :=
          Finset.sum_le_sum fun d _ => (hg x e).2 d
      _ = (g x e).support.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (card σ + 1) * H := mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_support_le_of_totalDegree_le_one _ (hg x e).1) (by linarith)
  have hL : ∀ x, coefficientWeightSum complexCoefficientL1Norm (∑ e, MvPolynomial.C (g x e) * MvPolynomial.X (φ x e) :
      MvPolynomial ι (MvPolynomial σ ℂ)) ≤ (card ε + 1) * (card σ + 1) * H := by
    intro x
    refine (coefficientWeightSum_sum_le complexCoefficientL1Norm b0 ba _ _).trans ?_
    simp_rw [MvPolynomial.C_mul_X_eq_monomial, coefficientWeightSum_monomial complexCoefficientL1Norm b0]
    have hX : (0 : ℝ) ≤ (card σ + 1) * H := mul_nonneg (by positivity) (by linarith)
    calc ∑ e, complexCoefficientL1Norm (g x e) ≤ ∑ _e : ε, ((card σ + 1) * H : ℝ) :=
          Finset.sum_le_sum fun e _ => hn1g x e
      _ = card ε * ((card σ + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (card ε + 1) * ((card σ + 1) * H) := mul_le_mul_of_nonneg_right (by linarith) hX
      _ = (card ε + 1) * (card σ + 1) * H := by ring
  refine ⟨?_, ?_⟩
  · rw [Finsupp.degree_apply]
    calc _ ≤ ∑ x ∈ m.support, 1 * m x :=
          totalDegree_coeff_prod_le_sum _ _ _ (fun x _ => totalDegree_coeff_pow_le_mul (hLd x) (m x)) m'
      _ = _ := by simp
  · change complexCoefficientL1Norm _ ≤ _
    refine (coeff_le_coefficientWeightSum complexCoefficientL1Norm b0 bn _ m').trans ?_
    refine (coefficientWeightSum_prod_le complexCoefficientL1Norm b0 bn ba bm b1 _ _).trans ?_
    calc _ ≤ ∏ x ∈ m.support, ((card ε + 1) * (card σ + 1) * H : ℝ) ^ m x :=
          Finset.prod_le_prod₀ (fun _ _ => coefficientWeightSum_nonneg _ bn _) fun x _ =>
            (coefficientWeightSum_pow_le complexCoefficientL1Norm b0 bn ba bm b1 _ _).trans
              (pow_le_pow_left₀ (coefficientWeightSum_nonneg _ bn _) (hL x) _)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem norm_coeff_seriesPairing_le {τ : Type} (p : MvPolynomial σ ℂ) (S : MvPowerSeries σ (MvPowerSeries τ ℂ)) (β : τ →₀ ℕ) {w : ℕ} {B M : ℝ} (hw : p.totalDegree ≤ w)
    (hB : ∑ d ∈ p.support, ‖p.coeff d‖ ≤ B) (M0 : 0 ≤ M) (hS : ∀ d : σ →₀ ℕ, d.degree ≤ w → ‖MvPowerSeries.coeff β (MvPowerSeries.coeff d S)‖ ≤ M) :
    ‖MvPowerSeries.coeff β (pr (p.map (algebraMap ℂ _)) S)‖ ≤ B * (w + 1) ^ w * M := by
  classical
  have hsub := MvPolynomial.support_map_subset (algebraMap ℂ (MvPowerSeries τ ℂ)) p
  unfold pr
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans ?_
  calc _ ≤ ∑ d ∈ p.support, ‖p.coeff d‖ * (((w : ℝ) + 1) ^ w * M) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdeg : d.degree ≤ w := by
          rw [Finsupp.degree_apply]
          exact (MvPolynomial.le_totalDegree hd).trans hw
        have hf : (∏ i, (d i).factorial : ℕ) ≤ (w + 1) ^ w := by
          have h1 := Nat.le_of_dvd (Nat.factorial_pos _)
            (Nat.prod_factorial_dvd_factorial_sum Finset.univ d)
          rw [← Finsupp.degree_eq_sum] at h1
          calc _ ≤ d.degree.factorial := h1
            _ ≤ d.degree ^ d.degree := Nat.factorial_le_pow _
            _ ≤ (w + 1) ^ d.degree := Nat.pow_le_pow_left (by omega) _
            _ ≤ (w + 1) ^ w := Nat.pow_le_pow_right (by omega) hdeg
        rw [MvPolynomial.coeff_map, ← Algebra.smul_def, map_smul, ← nsmul_eq_mul, map_nsmul,
          smul_eq_mul, nsmul_eq_mul, norm_mul, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast hf) (hS d hdeg)
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = (∑ d ∈ p.support, ‖p.coeff d‖) * (((w : ℝ) + 1) ^ w * M) := (Finset.sum_mul ..).symm
    _ ≤ B * (w + 1) ^ w * M := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hB (mul_nonneg (by positivity) M0)

end MumfordTateTateForms.LU
