import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.LowExponents

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG

def sectionPolynomialTerm {n m₀ r : ℕ} {ι : Type} (M : ℕ) (Q : (Fin n →₀ ℕ) → ι → MvPolynomial (Fin m₀) ℤ) (i : Fin r)
    (β : Fin n →₀ ℕ) (t : ι) : MvPolynomial ((Fin n ⊕ Fin m₀ ⊕ Fin r × ι) ⊕ Fin n) ℤ :=
  C ((M.factorial / ∏ j, (β j).factorial : ℕ) : ℤ) *
    aeval (fun j => X (.inl (.inr (.inl j)))) (Q β t) * X (.inl (.inr (.inr (i, t)))) * ∏ j, X (.inr j) ^ β j
def sectionPolynomial {n m₀ r : ℕ} {ι : Type} [Fintype ι] (M : ℕ) (Q : (Fin n →₀ ℕ) → ι → MvPolynomial (Fin m₀) ℤ) (i : Fin r) :
    MvPolynomial ((Fin n ⊕ Fin m₀ ⊕ Fin r × ι) ⊕ Fin n) ℤ :=
  ∑ β ∈ exponentsDegreeLt n M, ∑ t, sectionPolynomialTerm M Q i β t

theorem mvPolynomialLength_X_pow {V : Type} (v : V) (b : ℕ) : mvPolynomialLength (X v ^ b : MvPolynomial V ℤ) = 1 := by
  rw [X_pow_eq_monomial, mvPolynomialLength_monomial]; rfl

theorem low_sectionPolynomial {n m₀ r : ℕ} {ι : Type} [Fintype ι] (M C₀ : ℕ) (Q : (Fin n →₀ ℕ) → ι → MvPolynomial (Fin m₀) ℤ)
    (i : Fin r) (hQ : ∀ β ∈ exponentsDegreeLt n M, ∀ t, Low (C₀ * ((M + 1) * Nat.log 2 (M + 2))) (Q β t)) :
    Low ((2 * n + Fintype.card ι + 2 + C₀ * (m₀ + 1) + C₀ + 1) * ((M + 1) * Nat.log 2 (M + 2))) (sectionPolynomial M Q i) := by
  set E := (M + 1) * Nat.log 2 (M + 2) with hE
  have hE1 : M + 1 ≤ E := succ_le_succ_mul_log M
  have hA : ∀ β t, mvPolynomialLength (aeval (fun j => (X (.inl (.inr (.inl j))) : MvPolynomial ((Fin n ⊕ Fin m₀ ⊕ Fin r × ι) ⊕ Fin n) ℤ)) (Q β t)) ≤ mvPolynomialLength (Q β t) ∧
      (aeval (fun j => (X (.inl (.inr (.inl j))) : MvPolynomial ((Fin n ⊕ Fin m₀ ⊕ Fin r × ι) ⊕ Fin n) ℤ)) (Q β t)).totalDegree ≤ (Q β t).totalDegree := by
    intro β t
    have := length_aeval_le_and_totalDegree_aeval_le (fun j => (X (.inl (.inr (.inl j))) : MvPolynomial ((Fin n ⊕ Fin m₀ ⊕ Fin r × ι) ⊕ Fin n) ℤ)) (Q β t) 1 1 _ le_rfl
      (fun j => by rw [← pow_one (X _), mvPolynomialLength_X_pow]) (fun j => by rw [totalDegree_X]) le_rfl
    simpa using this
  have hP : ∀ β : Fin n →₀ ℕ, mvPolynomialLength (∏ j, X (.inr j) ^ β j : MvPolynomial ((Fin n ⊕ Fin m₀ ⊕ Fin r × ι) ⊕ Fin n) ℤ) ≤ 1 ∧
      (∏ j, X (.inr j) ^ β j : MvPolynomial ((Fin n ⊕ Fin m₀ ⊕ Fin r × ι) ⊕ Fin n) ℤ).totalDegree ≤ β.degree := by
    intro β
    refine ⟨(Finset.le_prod_of_submultiplicative mvPolynomialLength mvPolynomialLength_one.le mvPolynomialLength_mul_le _ _).trans (by simp [mvPolynomialLength_X_pow]), ?_⟩
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  have hT : ∀ β ∈ exponentsDegreeLt n M, ∀ t, mvPolynomialLength (sectionPolynomialTerm M Q i β t) ≤ M.factorial * 2 ^ (C₀ * E * (m₀ + 1)) ∧
      (sectionPolynomialTerm M Q i β t).totalDegree ≤ C₀ * E + 1 + M := by
    intro β hβ t
    unfold sectionPolynomialTerm
    have hl := mvPolynomialLength_le_two_pow_of_low _ _ (hQ β hβ t)
    rw [Fintype.card_fin] at hl
    have hb := mem_exponentsDegreeLt.1 hβ
    constructor
    · refine (mvPolynomialLength_mul_le _ _).trans ?_
      refine (Nat.mul_le_mul ((mvPolynomialLength_mul_le _ _).trans (Nat.mul_le_mul ((mvPolynomialLength_mul_le _ _).trans
        (Nat.mul_le_mul (le_of_eq (by rw [C_apply, mvPolynomialLength_monomial])) ((hA β t).1.trans hl)))
          (le_of_eq (by rw [← pow_one (X _), mvPolynomialLength_X_pow])))) (hP β).1).trans ?_
      simp only [mul_one]
      exact Nat.mul_le_mul (Nat.div_le_self _ _) le_rfl
    · refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
        (Nat.add_le_add (le_of_eq (totalDegree_C _)) ((hA β t).2.trans (hQ β hβ t).1))) (le_of_eq (totalDegree_X _)))) (hP β).2).trans ?_
      omega
  unfold sectionPolynomial
  refine low_of_totalDegree_le_of_length_le _ _ ?_ ?_
  · refine totalDegree_finsetSum_le fun β hβ => totalDegree_finsetSum_le fun t _ => (hT β hβ t).2.trans ?_
    have : C₀ * E + 1 + M ≤ (C₀ + 1) * E := by rw [add_mul, one_mul]; omega
    refine this.trans (Nat.mul_le_mul_right _ (by omega))
  · refine (mvPolynomialLength_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun β hβ => (mvPolynomialLength_sum_le _ _).trans (Finset.sum_le_sum fun t _ => (hT β hβ t).1)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h1 := (card_exponentsDegreeLt_le n M).trans (pow_le_two_pow_succ_mul_log M n)
    have h2 : Fintype.card ι ≤ 2 ^ (Fintype.card ι * E) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega)))
    have h3 := factorial_le_two_pow_succ_mul_log M
    calc (exponentsDegreeLt n M).card * (Fintype.card ι * (M.factorial * 2 ^ (C₀ * E * (m₀ + 1)))) ≤
        2 ^ (2 * n * E) * (2 ^ (Fintype.card ι * E) * (2 ^ (2 * E) * 2 ^ (C₀ * E * (m₀ + 1)))) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 le_rfl))
      _ = 2 ^ (2 * n * E + (Fintype.card ι * E + (2 * E + C₀ * E * (m₀ + 1)))) := by simp only [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
        have : (2 * n + Fintype.card ι + 2 + C₀ * (m₀ + 1) + C₀ + 1) * E =
          (2 * n * E + (Fintype.card ι * E + (2 * E + C₀ * E * (m₀ + 1)))) + (C₀ + 1) * E := by ring
        rw [this]; exact Nat.le_add_right _ _)


theorem ringHom_aeval_int_comm₂ {σ B C' : Type} [CommRing B] [CommRing C'] (φ : B →+* C') (f : σ → B) (P : MvPolynomial σ ℤ) :
    φ (aeval f P) = aeval (fun i => φ (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem prod_X_pow_fin_eq_monomial {n : ℕ} {A : Type} [CommRing A] (β : Fin n →₀ ℕ) :
    (∏ j, X j ^ β j : MvPolynomial (Fin n) A) = monomial β 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]; intro i; exact pow_zero _

theorem coeff_aeval_sectionPolynomial {n m₀ r : ℕ} {ι : Type} [Fintype ι] {A : Type} [CommRing A] (gc : (Fin n ⊕ Fin m₀ ⊕ Fin r × ι) → A)
    (M : ℕ) (Q : (Fin n →₀ ℕ) → ι → MvPolynomial (Fin m₀) ℤ) (i : Fin r) {β : Fin n →₀ ℕ} (hβ : β.degree < M) :
    (aeval (Sum.elim (fun γ => (C (gc γ) : MvPolynomial (Fin n) A)) X) (sectionPolynomial M Q i)).coeff β =
      ∑ t, ((M.factorial / ∏ j, (β j).factorial : ℕ) : A) * aeval (fun j => gc (.inr (.inl j))) (Q β t) *
        gc (.inr (.inr (i, t))) := by
  classical
  have key : ∀ β' t, aeval (Sum.elim (fun γ => (C (gc γ) : MvPolynomial (Fin n) A)) X) (sectionPolynomialTerm M Q i β' t) =
      C (((M.factorial / ∏ j, (β' j).factorial : ℕ) : A) * aeval (fun j => gc (.inr (.inl j))) (Q β' t) *
        gc (.inr (.inr (i, t)))) * monomial β' 1 := by
    intro β' t
    unfold sectionPolynomialTerm
    have e1 : aeval (Sum.elim (fun γ => (C (gc γ) : MvPolynomial (Fin n) A)) X)
        (aeval (fun j => (X (.inl (.inr (.inl j))) : MvPolynomial ((Fin n ⊕ Fin m₀ ⊕ Fin r × ι) ⊕ Fin n) ℤ)) (Q β' t)) =
        aeval (fun i => (C (gc (.inr (.inl i))) : MvPolynomial (Fin n) A)) (Q β' t) := by
      have := DFunLike.congr_fun (MvPolynomial.comp_aeval
        (fun j => (X (.inl (.inr (.inl j))) : MvPolynomial ((Fin n ⊕ Fin m₀ ⊕ Fin r × ι) ⊕ Fin n) ℤ))
        (aeval (Sum.elim (fun γ => (C (gc γ) : MvPolynomial (Fin n) A)) X))) (Q β' t)
      simp only [AlgHom.comp_apply, aeval_X, Sum.elim_inl] at this
      exact this
    have e2 : aeval (fun i => (C (gc (.inr (.inl i))) : MvPolynomial (Fin n) A)) (Q β' t) =
        C (aeval (fun j => gc (.inr (.inl j))) (Q β' t)) :=
      (ringHom_aeval_int_comm₂ (C : A →+* MvPolynomial (Fin n) A) (fun j => gc (.inr (.inl j))) (Q β' t)).symm
    rw [map_mul, map_mul, map_mul, aeval_C, e1, aeval_X, Sum.elim_inl, e2, map_prod]
    simp only [map_pow, aeval_X, Sum.elim_inr, prod_X_pow_fin_eq_monomial, map_mul, map_natCast, MvPolynomial.algebraMap_eq,
      RingHom.comp_apply, eq_intCast, Int.cast_natCast]
  unfold sectionPolynomial
  simp only [map_sum, key, coeff_sum, coeff_C_mul, coeff_monomial]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [h]) (fun h => absurd (mem_exponentsDegreeLt.2 hβ) h)]
  simp

theorem low_rename_equiv {V V' : Type} (e : V ≃ V') {s : ℕ} {P : MvPolynomial V ℤ} (h : Low s P) : Low s (rename e P) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, fun μ => ?_⟩
  have : μ = (μ.mapDomain e.symm).mapDomain e := by rw [← Finsupp.mapDomain_comp]; simp
  rw [this, coeff_rename_mapDomain _ e.injective]; exact h.2 _

theorem ringHom_map_eval_aeval_unit {E A : Type} [CommRing E] [CommRing A] (f : E →+* A) (P : Polynomial (MvPolynomial Unit ℤ)) (t x : E) :
    f (P.eval₂ (aeval fun _ : Unit => t).toRingHom x) = P.eval₂ (aeval fun _ : Unit => f t).toRingHom (f x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  exact MvPolynomial.ringHom_ext (fun c => by simp) (fun _ => by simp)

end MumfordTateTateForms.LU.S
