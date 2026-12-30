import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

noncomputable section
namespace MumfordTateTateForms.LG

open MvPolynomial Finset

section Size
variable {σ : Type*}

def PartsDef18 (P : MvPolynomial σ ℤ) : ℕ := ∑ μ ∈ P.support, (P.coeff μ).natAbs

def PartsDef16 (P : MvPolynomial σ ℤ) (d m : ℕ) : Prop := P.totalDegree ≤ d ∧ PartsDef18 P ≤ 2 ^ m

theorem parts_lemma38 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    PartsDef18 P = ∑ μ ∈ s, (P.coeff μ).natAbs := by
  unfold PartsDef18
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [MvPolynomial.mem_support_iff, not_not] at hμ
  simp [hμ]

theorem parts_lemma37 (P Q : MvPolynomial σ ℤ) : PartsDef18 (P + Q) ≤ PartsDef18 P + PartsDef18 Q := by
  classical
  rw [parts_lemma38 (s := P.support ∪ Q.support) MvPolynomial.support_add,
    parts_lemma38 (s := P.support ∪ Q.support) Finset.subset_union_left,
    parts_lemma38 (s := P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem parts_lemma43 : PartsDef18 (0 : MvPolynomial σ ℤ) = 0 := by simp [PartsDef18]

theorem parts_lemma41 (P : MvPolynomial σ ℤ) : PartsDef18 (-P) = PartsDef18 P := by
  simp [PartsDef18, MvPolynomial.support_neg]

theorem parts_lemma39 (a : σ →₀ ℕ) (c : ℤ) : PartsDef18 (monomial a c) = c.natAbs := by
  classical
  rw [parts_lemma38 (s := {a}) MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem parts_lemma42 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    PartsDef18 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, PartsDef18 (f i) :=
  Finset.le_sum_of_subadditive PartsDef18 parts_lemma43.le parts_lemma37 s f

theorem parts_lemma40 (P Q : MvPolynomial σ ℤ) : PartsDef18 (P * Q) ≤ PartsDef18 P * PartsDef18 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    calc P * Q = (∑ a ∈ P.support, monomial a (P.coeff a)) * ∑ b ∈ Q.support, monomial b (Q.coeff b) := by
          rw [← P.as_sum, ← Q.as_sum]
      _ = _ := by rw [Finset.sum_mul_sum]; simp only [MvPolynomial.monomial_mul]
  rw [h]
  calc PartsDef18 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        (parts_lemma42 _ _).trans (Finset.sum_le_sum fun a _ => (parts_lemma42 _ _).trans
          (Finset.sum_le_sum fun b _ => by rw [parts_lemma39, Int.natAbs_mul]))
    _ = PartsDef18 P * PartsDef18 Q := by unfold PartsDef18; rw [Finset.sum_mul_sum]

theorem parts_lemma34 (P : MvPolynomial σ ℤ) (μ : σ →₀ ℕ) : (P.coeff μ).natAbs ≤ PartsDef18 P := by
  by_cases h : μ ∈ P.support
  · exact Finset.single_le_sum (f := fun μ => (P.coeff μ).natAbs) (fun _ _ => Nat.zero_le _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]

theorem parts_lemma23 {P : MvPolynomial σ ℤ} {d m d' m' : ℕ} (hd : d ≤ d') (hm : m ≤ m')
    (h : PartsDef16 P d m) : PartsDef16 P d' m' :=
  ⟨h.1.trans hd, h.2.trans (Nat.pow_le_pow_right (by norm_num) hm)⟩

theorem parts_lemma21 {P Q : MvPolynomial σ ℤ} {d m d' m' : ℕ} (hP : PartsDef16 P d m)
    (hQ : PartsDef16 Q d' m') : PartsDef16 (P + Q) (max d d') (max m m' + 1) := by
  refine ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le_max hP.1 hQ.1), ?_⟩
  have h1 : 2 ^ m ≤ 2 ^ max m m' := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ m' ≤ 2 ^ max m m' := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have := parts_lemma37 P Q
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  omega

theorem parts_lemma25 {P : MvPolynomial σ ℤ} {d m : ℕ} (h : PartsDef16 P d m) : PartsDef16 (-P) d m :=
  ⟨by rw [MvPolynomial.totalDegree_neg]; exact h.1, by rw [parts_lemma41]; exact h.2⟩

theorem parts_lemma30 {P Q : MvPolynomial σ ℤ} {d m d' m' : ℕ} (hP : PartsDef16 P d m)
    (hQ : PartsDef16 Q d' m') : PartsDef16 (P - Q) (max d d') (max m m' + 1) := by
  rw [sub_eq_add_neg]; exact parts_lemma21 hP (parts_lemma25 hQ)

theorem parts_lemma24 {P Q : MvPolynomial σ ℤ} {d m d' m' : ℕ} (hP : PartsDef16 P d m)
    (hQ : PartsDef16 Q d' m') : PartsDef16 (P * Q) (d + d') (m + m') := by
  refine ⟨(MvPolynomial.totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  rw [pow_add]
  exact (parts_lemma40 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)

theorem parts_lemma27 : PartsDef16 (1 : MvPolynomial σ ℤ) 0 0 := by
  refine ⟨by simp, ?_⟩
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, parts_lemma39]; simp

theorem parts_lemma28 {P : MvPolynomial σ ℤ} {d m : ℕ} (h : PartsDef16 P d m) :
    ∀ k : ℕ, PartsDef16 (P ^ k) (k * d) (k * m)
  | 0 => by simpa using parts_lemma27
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact parts_lemma24 (parts_lemma28 h k) h

theorem parts_lemma29 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {d m : ℕ}
    (h : ∀ i ∈ s, PartsDef16 (f i) d m) : PartsDef16 (∏ i ∈ s, f i) (s.card * d) (s.card * m) := by
  induction s using Finset.cons_induction with
  | empty => simpa using parts_lemma27
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, Nat.succ_mul, add_comm (s.card * d),
      add_comm (s.card * m)]
    exact parts_lemma24 (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem parts_lemma31 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {d m r : ℕ}
    (hs : s.card ≤ 2 ^ r) (h : ∀ i ∈ s, PartsDef16 (f i) d m) :
    PartsDef16 (∑ i ∈ s, f i) d (m + r) := by
  refine ⟨MvPolynomial.totalDegree_finsetSum_le fun i hi => (h i hi).1, ?_⟩
  refine (parts_lemma42 s f).trans ((Finset.sum_le_card_nsmul s _ (2 ^ m) fun i hi => (h i hi).2).trans ?_)
  rw [smul_eq_mul, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ hs

theorem parts_lemma18 {c : ℤ} {m : ℕ} (h : c.natAbs ≤ 2 ^ m) : PartsDef16 (C c : MvPolynomial σ ℤ) 0 m :=
  ⟨(MvPolynomial.totalDegree_C c).le, by rw [MvPolynomial.C_apply, parts_lemma39]; exact h⟩

theorem parts_lemma20 (i : σ) : PartsDef16 (X i : MvPolynomial σ ℤ) 1 0 :=
  ⟨by simp, by rw [MvPolynomial.X, parts_lemma39]; simp⟩

theorem parts_lemma32 : PartsDef16 (0 : MvPolynomial σ ℤ) 0 0 := ⟨by simp, by simp [parts_lemma43]⟩

end Size

section Arith

theorem LGETw_digits (b : ℕ) (hb : 0 < b) :
    ∀ (L e : ℕ), e < b ^ L → ∑ t ∈ range L, b ^ t * (e / b ^ t % b) = e
  | 0, e, h => by simp at h; simp [h]
  | L + 1, e, h => by
    have hd : e / b < b ^ L := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at h)
    have ih := LGETw_digits b hb L (e / b) hd
    rw [Finset.sum_range_succ']
    have hs : ∀ t, b ^ (t + 1) * (e / b ^ (t + 1) % b) = b * (b ^ t * (e / b / b ^ t % b)) := by
      intro t; rw [pow_succ', Nat.div_div_eq_div_mul]; ring
    simp only [hs, ← Finset.mul_sum, ih, pow_zero, Nat.div_one, one_mul]
    exact Nat.div_add_mod e b

theorem parts_lemma44 {R : Type*} [CommRing R] (x δ : R) (j e : ℕ) (h : δ ^ j = 0) :
    (x + δ) ^ e = ∑ i ∈ range j, (e.choose i : R) * x ^ (e - i) * δ ^ i := by
  rw [add_comm x δ, add_pow]
  have h1 : ∑ m ∈ range (e + 1), δ ^ m * x ^ (e - m) * (e.choose m : R) =
      ∑ m ∈ range (e + 1 + j), δ ^ m * x ^ (e - m) * (e.choose m : R) := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m _ hm => ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  have h2 : ∑ i ∈ range j, (e.choose i : R) * x ^ (e - i) * δ ^ i =
      ∑ i ∈ range (e + 1 + j), (e.choose i : R) * x ^ (e - i) * δ ^ i := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m _ hm => ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [pow_eq_zero_of_le hm h, mul_zero]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem parts_lemma36 {V : Type} (μ : V →₀ ℕ) (v : V) : μ v ≤ μ.sum fun _ e => e := by
  classical
  by_cases h : v ∈ μ.support
  · exact Finset.single_le_sum (f := fun x => μ x) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.mem_support_iff, not_not] at h
    rw [h]; exact Nat.zero_le _

theorem parts_lemma33 {V : Type} [Fintype V] (F : MvPolynomial V ℤ) (N : ℕ) (hF : F.totalDegree ≤ N) :
    F.support.card ≤ (N + 1) ^ Fintype.card V := by
  classical
  have hle : ∀ μ ∈ F.support, ∀ v, μ v ≤ N := fun μ hμ v =>
    (parts_lemma36 μ v).trans ((MvPolynomial.le_totalDegree hμ).trans hF)
  let f : (V →₀ ℕ) → V → Fin (N + 1) := fun μ v => ⟨min (μ v) N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hinj : Set.InjOn f (F.support : Set (V →₀ ℕ)) := by
    intro μ hμ μ' hμ' h
    ext v
    have h0 := congrFun h v
    simp only [f, Fin.mk.injEq] at h0
    have h1 := hle μ (Finset.mem_coe.1 hμ) v
    have h2 := hle μ' (Finset.mem_coe.1 hμ') v
    omega
  calc F.support.card ≤ (Finset.univ : Finset (V → Fin (N + 1))).card :=
        Finset.card_le_card_of_injOn f (by intro μ _; exact Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = (N + 1) ^ Fintype.card V := by simp

theorem parts_lemma45 (κ B : ℕ) : κ ^ B + 1 ≤ 2 ^ (κ * B + 1) := by
  have h1 : κ ^ B ≤ 2 ^ (κ * B) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le B
  have h2 : 1 ≤ 2 ^ (κ * B) := Nat.one_le_two_pow
  rw [pow_succ]; omega

theorem parts_lemma35 (c B n : ℕ) : ∃ K0, ∀ κ ≥ K0, 2 ≤ κ ∧
    ((B + 1) * (κ * (c * (κ + 2))) + (κ * B + 1)) * (n + 1) ≤ κ ^ 3 := by
  refine ⟨4 * (((B + 1) * c + B + 1) * (n + 1)) + 2, fun κ hκ => ⟨by omega, ?_⟩⟩
  have hk : κ ≤ κ * κ := Nat.le_mul_self κ
  have hk1 : 1 ≤ κ * κ := Nat.mul_le_mul (by omega : 1 ≤ κ) (by omega : 1 ≤ κ)
  have a1 : (B + 1) * c * κ ≤ (B + 1) * c * (κ * κ) := Nat.mul_le_mul le_rfl hk
  have a2 : B * κ ≤ B * (κ * κ) := Nat.mul_le_mul le_rfl hk
  have inner : (B + 1) * (κ * (c * (κ + 2))) + (κ * B + 1) ≤
      ((B + 1) * c + B + 1) * (4 * (κ * κ)) := by
    have e1 : (B + 1) * (κ * (c * (κ + 2))) + (κ * B + 1) = (B + 1) * c * (κ * κ) + 2 * ((B + 1) * c * κ) + B * κ + 1 := by ring
    have e2 : ((B + 1) * c + B + 1) * (4 * (κ * κ)) = 4 * ((B + 1) * c * (κ * κ)) + 4 * (B * (κ * κ)) + 4 * (κ * κ) := by ring
    rw [e1, e2]; omega
  calc ((B + 1) * (κ * (c * (κ + 2))) + (κ * B + 1)) * (n + 1)
      ≤ ((B + 1) * c + B + 1) * (4 * (κ * κ)) * (n + 1) := Nat.mul_le_mul inner le_rfl
    _ = (4 * (((B + 1) * c + B + 1) * (n + 1))) * (κ * κ) := by ring
    _ ≤ κ * (κ * κ) := Nat.mul_le_mul (by omega) le_rfl
    _ = κ ^ 3 := by ring

end Arith

end MumfordTateTateForms.LG
