import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.Defs

open MvPolynomial
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG (Low)

def mvPolynomialLength {V : Type} (g : MvPolynomial V ℤ) : ℕ := ∑ μ ∈ g.support, (g.coeff μ).natAbs

lemma nat_lt_two_pow_self₃ (k : ℕ) : k < 2 ^ k := by
  first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _ | exact Nat.lt_two_pow k

lemma mvPolynomialLength_eq_sum_of_support_subset {V : Type} (g : MvPolynomial V ℤ) (S : Finset (V →₀ ℕ)) (h : g.support ⊆ S) :
    mvPolynomialLength g = ∑ μ ∈ S, (g.coeff μ).natAbs := by
  unfold mvPolynomialLength
  refine Finset.sum_subset h fun μ _ hμ => ?_
  simp only [mem_support_iff, not_not] at hμ
  simp [hμ]

lemma natAbs_coeff_le_mvPolynomialLength {V : Type} (g : MvPolynomial V ℤ) (μ : V →₀ ℕ) : (g.coeff μ).natAbs ≤ mvPolynomialLength g := by
  by_cases h : μ ∈ g.support
  · exact Finset.single_le_sum (f := fun μ => (g.coeff μ).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp only [mem_support_iff, not_not] at h
    simp [h]

lemma mvPolynomialLength_add_le {V : Type} (g h : MvPolynomial V ℤ) : mvPolynomialLength (g + h) ≤ mvPolynomialLength g + mvPolynomialLength h := by
  classical
  have hs : (g + h).support ⊆ g.support ∪ h.support := fun μ hμ => by
    simp only [Finset.mem_union, mem_support_iff, MvPolynomial.coeff_add] at hμ ⊢
    by_contra hc
    push_neg at hc
    rw [hc.1, hc.2] at hμ
    exact hμ (add_zero 0)
  rw [mvPolynomialLength_eq_sum_of_support_subset (g + h) _ hs, mvPolynomialLength_eq_sum_of_support_subset g _ Finset.subset_union_left,
    mvPolynomialLength_eq_sum_of_support_subset h _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

lemma mvPolynomialLength_zero {V : Type} : mvPolynomialLength (0 : MvPolynomial V ℤ) = 0 := by simp [mvPolynomialLength]

lemma mvPolynomialLength_sum_le {V ι : Type} (s : Finset ι) (f : ι → MvPolynomial V ℤ) :
    mvPolynomialLength (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvPolynomialLength (f i) :=
  Finset.le_sum_of_subadditive mvPolynomialLength mvPolynomialLength_zero.le mvPolynomialLength_add_le s f

lemma mvPolynomialLength_monomial {V : Type} (m : V →₀ ℕ) (c : ℤ) : mvPolynomialLength (monomial m c) = c.natAbs := by
  classical
  rw [mvPolynomialLength_eq_sum_of_support_subset _ {m} support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

lemma mvPolynomialLength_one {V : Type} : mvPolynomialLength (1 : MvPolynomial V ℤ) = 1 := by
  rw [← C_1, C_apply, mvPolynomialLength_monomial]
  rfl

lemma mvPolynomialLength_mul_le {V : Type} (g h : MvPolynomial V ℤ) : mvPolynomialLength (g * h) ≤ mvPolynomialLength g * mvPolynomialLength h := by
  conv_lhs => rw [g.as_sum, h.as_sum, Finset.sum_mul_sum]
  refine (mvPolynomialLength_sum_le _ _).trans ?_
  show _ ≤ (∑ a ∈ g.support, (g.coeff a).natAbs) * ∑ b ∈ h.support, (h.coeff b).natAbs
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (mvPolynomialLength_sum_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun b _ => by rw [monomial_mul, mvPolynomialLength_monomial, Int.natAbs_mul]

lemma mvPolynomialLength_pow_le {V : Type} (g : MvPolynomial V ℤ) (k : ℕ) : mvPolynomialLength (g ^ k) ≤ mvPolynomialLength g ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mvPolynomialLength_one]
  | succ k ih => rw [pow_succ, pow_succ]; exact (mvPolynomialLength_mul_le _ _).trans (Nat.mul_le_mul ih le_rfl)

lemma mvPolynomialLength_le_two_pow_of_low {V : Type} [Fintype V] (s : ℕ) (g : MvPolynomial V ℤ) (h : Low s g) :
    mvPolynomialLength g ≤ 2 ^ (s * (Fintype.card V + 1)) := by
  classical
  have hc : g.support.card ≤ (s + 1) ^ Fintype.card V := by
    have := Finset.card_le_card_of_injOn (fun μ : V →₀ ℕ => (⇑μ : V → ℕ))
      (s := g.support) (t := Fintype.piFinset fun _ : V => Finset.range (s + 1)) ?_ ?_
    · simpa using this
    · intro μ hμ
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hμ ⊢
      intro v
      have h1 := le_totalDegree hμ
      have h2 : μ v ≤ μ.sum fun _ e => e := by
        by_cases hv : v ∈ μ.support
        · exact Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _) hv
        · simp only [Finsupp.mem_support_iff, not_not] at hv
          rw [hv]
          exact Nat.zero_le _
      have h3 := h.1
      omega
    · intro a _ b _ hab
      exact DFunLike.coe_injective hab
  calc mvPolynomialLength g ≤ ∑ μ ∈ g.support, 2 ^ s := Finset.sum_le_sum fun μ _ => by
          have := h.2 μ
          rw [← Int.natCast_natAbs] at this
          exact_mod_cast this
    _ = g.support.card * 2 ^ s := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ s) ^ Fintype.card V * 2 ^ s :=
          Nat.mul_le_mul (hc.trans (Nat.pow_le_pow_left (nat_lt_two_pow_self₃ s) _)) le_rfl
    _ = 2 ^ (s * (Fintype.card V + 1)) := by rw [← pow_mul, ← pow_add, mul_add_one]

lemma low_of_totalDegree_le_of_length_le {V : Type} (t : ℕ) (g : MvPolynomial V ℤ) (hd : g.totalDegree ≤ t)
    (hn : mvPolynomialLength g ≤ 2 ^ t) : Low t g :=
  ⟨hd, fun μ => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (natAbs_coeff_le_mvPolynomialLength g μ).trans hn⟩

lemma length_aeval_le_and_totalDegree_aeval_le {V I : Type} (x : I → MvPolynomial V ℤ) (F : MvPolynomial I ℤ) (M D T : ℕ)
    (hM1 : 1 ≤ M) (hM : ∀ i, mvPolynomialLength (x i) ≤ M) (hD : ∀ i, (x i).totalDegree ≤ D)
    (hT : F.totalDegree ≤ T) :
    mvPolynomialLength (aeval x F) ≤ mvPolynomialLength F * M ^ T ∧ (aeval x F).totalDegree ≤ D * T := by
  have hF : aeval x F = ∑ m ∈ F.support, C (F.coeff m) * ∏ i ∈ m.support, x i ^ m i := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, algebraMap_eq]
    rfl
  have hdeg : ∀ m ∈ F.support, (∑ i ∈ m.support, m i) ≤ T := fun m hm =>
    (le_totalDegree hm).trans hT
  rw [hF]
  constructor
  · refine (mvPolynomialLength_sum_le _ _).trans ?_
    show _ ≤ (∑ m ∈ F.support, (F.coeff m).natAbs) * M ^ T
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => (mvPolynomialLength_mul_le _ _).trans ?_
    rw [C_apply, mvPolynomialLength_monomial]
    refine Nat.mul_le_mul le_rfl ((Finset.le_prod_of_submultiplicative mvPolynomialLength mvPolynomialLength_one.le mvPolynomialLength_mul_le _ _).trans ?_)
    calc ∏ i ∈ m.support, mvPolynomialLength (x i ^ m i) ≤ ∏ i ∈ m.support, M ^ m i :=
          Finset.prod_le_prod' fun i _ => (mvPolynomialLength_pow_le _ _).trans (Nat.pow_le_pow_left (hM i) _)
      _ = M ^ ∑ i ∈ m.support, m i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M ^ T := Nat.pow_le_pow_right hM1 (hdeg m hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (x i ^ m i).totalDegree ≤ ∑ i ∈ m.support, D * m i :=
          Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by
            rw [mul_comm D]
            exact Nat.mul_le_mul le_rfl (hD i))
      _ = D * ∑ i ∈ m.support, m i := (Finset.mul_sum _ _ _).symm
      _ ≤ D * T := Nat.mul_le_mul le_rfl (hdeg m hm)

theorem lowProperty_holds : LowPolynomialComposition := by
  unfold LowPolynomialComposition
  intro V I _ _
  constructor
  · intro F
    refine ⟨mvPolynomialLength F + (Fintype.card V + 1) * F.totalDegree + F.totalDegree, fun s x hs hx => ?_⟩
    have h := length_aeval_le_and_totalDegree_aeval_le x F (2 ^ (s * (Fintype.card V + 1))) s F.totalDegree
      (Nat.succ_le_of_lt (by positivity)) (fun i => mvPolynomialLength_le_two_pow_of_low s _ (hx i)) (fun i => (hx i).1) le_rfl
    refine low_of_totalDegree_le_of_length_le _ _ (h.2.trans ?_) (h.1.trans ?_)
    · rw [mul_comm s]
      exact Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl
    · have h1 : mvPolynomialLength F ≤ 2 ^ (mvPolynomialLength F * s) :=
        (nat_lt_two_pow_self₃ _).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ hs))
      calc mvPolynomialLength F * (2 ^ (s * (Fintype.card V + 1))) ^ F.totalDegree
          ≤ 2 ^ (mvPolynomialLength F * s) * 2 ^ (s * (Fintype.card V + 1) * F.totalDegree) := by
            rw [← pow_mul]
            exact Nat.mul_le_mul h1 le_rfl
        _ = 2 ^ (mvPolynomialLength F * s + s * (Fintype.card V + 1) * F.totalDegree) := (pow_add _ _ _).symm
        _ ≤ 2 ^ ((mvPolynomialLength F + (Fintype.card V + 1) * F.totalDegree + F.totalDegree) * s) := by
            refine Nat.pow_le_pow_right two_pos ?_
            rw [show (mvPolynomialLength F + (Fintype.card V + 1) * F.totalDegree + F.totalDegree) * s =
              mvPolynomialLength F * s + s * (Fintype.card V + 1) * F.totalDegree + F.totalDegree * s by ring]
            exact Nat.le_add_right _ _
  · intro x
    refine ⟨Fintype.card I + 1 + (1 + ∑ i, mvPolynomialLength (x i)) + ∑ i, (x i).totalDegree,
      fun s F hs hF => ?_⟩
    have hM : ∀ i, mvPolynomialLength (x i) ≤ 1 + ∑ i, mvPolynomialLength (x i) := fun i =>
      (Finset.single_le_sum (f := fun i => mvPolynomialLength (x i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    have hD : ∀ i, (x i).totalDegree ≤ ∑ i, (x i).totalDegree := fun i =>
      Finset.single_le_sum (f := fun i => (x i).totalDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h := length_aeval_le_and_totalDegree_aeval_le x F _ _ s (Nat.le_add_right 1 _) hM hD hF.1
    refine low_of_totalDegree_le_of_length_le _ _ (h.2.trans (Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl)) (h.1.trans ?_)
    calc mvPolynomialLength F * (1 + ∑ i, mvPolynomialLength (x i)) ^ s
        ≤ 2 ^ (s * (Fintype.card I + 1)) * 2 ^ ((1 + ∑ i, mvPolynomialLength (x i)) * s) := by
          exact Nat.mul_le_mul (mvPolynomialLength_le_two_pow_of_low s F hF)
            ((Nat.pow_le_pow_left (nat_lt_two_pow_self₃ _).le _).trans (le_of_eq (pow_mul 2 _ s).symm))
      _ = 2 ^ (s * (Fintype.card I + 1) + (1 + ∑ i, mvPolynomialLength (x i)) * s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ ((Fintype.card I + 1 + (1 + ∑ i, mvPolynomialLength (x i)) + ∑ i, (x i).totalDegree) * s) := by
          refine Nat.pow_le_pow_right two_pos ?_
          rw [show (Fintype.card I + 1 + (1 + ∑ i, mvPolynomialLength (x i)) + ∑ i, (x i).totalDegree) * s =
            s * (Fintype.card I + 1) + (1 + ∑ i, mvPolynomialLength (x i)) * s + (∑ i, (x i).totalDegree) * s by ring]
          exact Nat.le_add_right _ _

end MumfordTateTateForms.LU
