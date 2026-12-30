import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Polynomial Finset

section

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  {Φ : Type*} [NormedField Φ] [IsUltrametricDist Φ] [NormedAlgebra C Φ]

theorem exists_finset_unit_ball_one_le_norm_sub (hres : ∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (n : ℕ) : ∃ T : Finset C, T.card = n ∧ (∀ t ∈ T, ‖t‖ ≤ 1) ∧
      ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → 1 ≤ ‖t - t'‖ := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨T, hcard, hle, hsep⟩ := ih
    obtain ⟨x, hx, hxs⟩ := hres T
    have hxT : x ∉ T := by
      intro h
      have := hxs x h (hle x h)
      simp at this
      linarith
    refine ⟨insert x T, by rw [Finset.card_insert_of_notMem hxT, hcard], ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hx
      · exact hle t ht
    · intro t ht t' ht' hne
      rw [Finset.mem_insert] at ht ht'
      rcases ht with ht | ht <;> rcases ht' with ht' | ht'
      · exact absurd (ht.trans ht'.symm) hne
      · rw [ht]; exact hxs t' ht' (hle t' ht')
      · rw [ht', ← norm_neg, neg_sub]; exact hxs t ht (hle t ht)
      · exact hsep t ht t' ht' hne

def weightedCoeffLeOne (r : ℝ) (Q : Φ[X]) : Prop := ∀ k, ‖Q.coeff k‖ * r ^ k ≤ 1

omit [NormedAlgebra C Φ] in
theorem weightedCoeffLeOne_mul {r : ℝ} (hr : 0 < r) {Q₁ Q₂ : Φ[X]} (h₁ : weightedCoeffLeOne r Q₁)
    (h₂ : weightedCoeffLeOne r Q₂) : weightedCoeffLeOne r (Q₁ * Q₂) := by
  intro k
  rw [coeff_mul]
  have hrk : 0 < r ^ k := pow_pos hr k
  rw [← le_div_iff₀ hrk, one_div]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (inv_nonneg.mpr hrk.le) ?_
  intro x hx
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have e1 : ‖Q₁.coeff x.1‖ ≤ (r ^ x.1)⁻¹ := by
    rw [← one_div, le_div_iff₀ (pow_pos hr _)]; exact h₁ x.1
  have e2 : ‖Q₂.coeff x.2‖ ≤ (r ^ x.2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (pow_pos hr _)]; exact h₂ x.2
  rw [norm_mul, ← hx, pow_add, mul_inv]
  exact mul_le_mul e1 e2 (norm_nonneg _) (inv_nonneg.mpr (pow_pos hr _).le)

omit [NormedAlgebra C Φ] in
theorem weightedCoeffLeOne_one {r : ℝ} : weightedCoeffLeOne r (1 : Φ[X]) := by
  intro k
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

omit [NormedAlgebra C Φ] in
theorem weightedCoeffLeOne_prod {r : ℝ} (hr : 0 < r) {ι : Type*} (s : Finset ι) (f : ι → Φ[X])
    (hf : ∀ i ∈ s, weightedCoeffLeOne r (f i)) : weightedCoeffLeOne r (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffLeOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact weightedCoeffLeOne_mul hr (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [NormedAlgebra C Φ] in
theorem weightedCoeffLeOne_basisDivisor {r : ℝ} (hr : 0 < r) (x y : Φ) (hxy : r ≤ ‖x - y‖)
    (hy : ‖y‖ ≤ r) : weightedCoeffLeOne r (Lagrange.basisDivisor x y) := by
  have hxy0 : x - y ≠ 0 := by
    intro h; rw [h, norm_zero] at hxy; linarith
  have hinv : ‖(x - y)⁻¹‖ ≤ r⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ hr hxy
  intro k
  unfold Lagrange.basisDivisor
  rw [mul_sub, coeff_sub, ← C_mul, coeff_C_mul, coeff_X, coeff_C]
  rcases k with _ | _ | k
  · simp only [pow_zero, mul_one, if_neg (by decide : ¬ (1 = 0)), mul_zero, if_true, zero_sub,
      norm_neg, norm_mul]
    calc ‖(x - y)⁻¹‖ * ‖y‖ ≤ r⁻¹ * r := mul_le_mul hinv hy (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  · simp only [if_true, mul_one, if_neg (by decide : ¬ (0 + 1 = 0)), sub_zero, zero_add, pow_one]
    calc ‖(x - y)⁻¹‖ * r ≤ r⁻¹ * r := mul_le_mul_of_nonneg_right hinv hr.le
      _ = 1 := inv_mul_cancel₀ hr.ne'
  · simp

theorem norm_coeff_mul_pow_le_of_eval_le
    (hres : ∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (Q : Φ[X]) (c : C) (hc : c ≠ 0) (M : ℝ)
    (hM : ∀ z : C, ‖z‖ ≤ ‖c‖ → ‖Q.eval (algebraMap C Φ z)‖ ≤ M) :
    ∀ k, ‖Q.coeff k‖ * ‖c‖ ^ k ≤ M := by
  classical
  intro k
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  obtain ⟨T, hcard, hle, hsep⟩ := exists_finset_unit_ball_one_le_norm_sub hres (Q.natDegree + 1)
  set v : C → Φ := fun t => algebraMap C Φ (c * t) with hv
  have hinj : Set.InjOn v T := by
    intro t _ t' _ h
    have h2 : c * t = c * t' := (algebraMap C Φ).injective h
    exact mul_left_cancel₀ hc h2
  have hdeg : Q.degree < T.card := by
    rw [hcard]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _)
  have hQ := Lagrange.eq_interpolate hinj hdeg
  have hnv : ∀ t, ‖v t‖ = ‖c‖ * ‖t‖ := by
    intro t; simp [hv, norm_algebraMap', norm_mul]
  have hWb : ∀ i ∈ T, weightedCoeffLeOne ‖c‖ (Lagrange.basis T v i) := by
    intro i hi
    unfold Lagrange.basis
    refine weightedCoeffLeOne_prod hr _ _ fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjT : j ∈ T := Finset.mem_of_mem_erase hj
    refine weightedCoeffLeOne_basisDivisor hr _ _ ?_ ?_
    · have : v i - v j = algebraMap C Φ (c * (i - j)) := by simp [hv, mul_sub]
      rw [this, norm_algebraMap', norm_mul]
      have := hsep i hi j hjT (Ne.symm hji)
      nlinarith [norm_nonneg (i - j)]
    · rw [hnv]; nlinarith [hle j hjT, norm_nonneg j]
  rw [hQ]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]
  have hck : 0 < ‖c‖ ^ k := pow_pos hr k
  rw [← le_div_iff₀ hck]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hM0 hck.le) ?_
  intro i hi
  rw [norm_mul]
  have h1 : ‖Q.eval (v i)‖ ≤ M := hM (c * i) (by rw [norm_mul]; nlinarith [hle i hi, norm_nonneg c])
  have h2 : ‖(Lagrange.basis T v i).coeff k‖ ≤ 1 / ‖c‖ ^ k := by
    rw [le_div_iff₀ hck]; exact hWb i hi k
  calc ‖Q.eval (v i)‖ * ‖(Lagrange.basis T v i).coeff k‖ ≤ M * (1 / ‖c‖ ^ k) :=
        mul_le_mul h1 h2 (norm_nonneg _) hM0
    _ = M / ‖c‖ ^ k := by ring

end

section Multi

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  {Φ : Type*} [NormedField Φ] [IsUltrametricDist Φ] [NormedAlgebra C Φ]

theorem norm_mvPolynomial_coeff_mul_prod_le_of_eval_le
    (hres : ∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖) :
    ∀ (g : ℕ) (P : MvPolynomial (Fin g) Φ) (c : Fin g → C), (∀ i, c i ≠ 0) → ∀ M : ℝ,
      (∀ y : Fin g → C, (∀ i, ‖y i‖ ≤ ‖c i‖) →
        ‖MvPolynomial.eval (fun i => algebraMap C Φ (y i)) P‖ ≤ M) →
      ∀ I : Fin g →₀ ℕ, ‖MvPolynomial.coeff I P‖ * ∏ i, ‖c i‖ ^ I i ≤ M := by
  intro g
  induction g with
  | zero =>
    intro P c _ M hM I
    have hI : I = 0 := Subsingleton.elim _ _
    subst hI
    have h := hM (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    have hP : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := CompatibilityTheory.MvPolynomial.eq_C_of_isEmpty P
    rw [hP, MvPolynomial.eval_C] at h
    rw [hP, CompatibilityTheory.MvPolynomial.coeff_C]
    simpa using h
  | succ g ih =>
    intro P c hc M hM I
    set Q := MvPolynomial.finSuccEquiv Φ g P with hQ
    have hr0 : 0 < ‖c 0‖ := norm_pos_iff.mpr (hc 0)
    have key : ∀ k (y' : Fin g → C), (∀ i, ‖y' i‖ ≤ ‖c i.succ‖) →
        ‖MvPolynomial.eval (fun i => algebraMap C Φ (y' i)) (Q.coeff k)‖ ≤ M / ‖c 0‖ ^ k := by
      intro k y' hy'
      rw [le_div_iff₀ (pow_pos hr0 k)]
      have h1 := norm_coeff_mul_pow_le_of_eval_le hres (Q.map (MvPolynomial.eval (fun i => algebraMap C Φ (y' i))))
        (c 0) (hc 0) M (by
          intro z hz
          rw [← MvPolynomial.eval_eq_eval_mv_eval']
          have : (Fin.cons (algebraMap C Φ z) (fun i => algebraMap C Φ (y' i)) : Fin (g + 1) → Φ)
              = fun i => algebraMap C Φ ((Fin.cons z y' : Fin (g + 1) → C) i) := by
            funext i; refine Fin.cases ?_ ?_ i <;> simp
          rw [this]
          refine hM _ fun i => ?_
          refine Fin.cases ?_ ?_ i
          · simpa using hz
          · intro j; simpa using hy' j) k
      rwa [Polynomial.coeff_map] at h1
    have hI : I = Finsupp.cons (I 0) (Finsupp.tail I) := (Finsupp.cons_tail I).symm
    have hcoeff : MvPolynomial.coeff I P = MvPolynomial.coeff (Finsupp.tail I) (Q.coeff (I 0)) := by
      rw [hQ, CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff, ← hI]
    have hIH := ih (Q.coeff (I 0)) (fun i => c i.succ) (fun i => hc i.succ) _ (key (I 0))
      (Finsupp.tail I)
    rw [hcoeff, Fin.prod_univ_succ]
    have htail : ∀ i : Fin g, (Finsupp.tail I) i = I i.succ := fun i => rfl
    simp only [htail] at hIH
    rw [le_div_iff₀ (pow_pos hr0 _)] at hIH
    calc ‖MvPolynomial.coeff (Finsupp.tail I) (Q.coeff (I 0))‖ *
          (‖c 0‖ ^ I 0 * ∏ i : Fin g, ‖c i.succ‖ ^ I i.succ)
        = ‖MvPolynomial.coeff (Finsupp.tail I) (Q.coeff (I 0))‖ *
          (∏ i : Fin g, ‖c i.succ‖ ^ I i.succ) * ‖c 0‖ ^ I 0 := by ring
      _ ≤ M := hIH

theorem polydiscSupEqGaussNorm_thm : polydiscSupEqGaussNorm := by
  intro C _ _ Φ _ _ _ hres g P r hr M hM I
  choose c hc0 hcr using hr
  have h := norm_mvPolynomial_coeff_mul_prod_le_of_eval_le hres g P c hc0 M (by
    intro y hy; exact hM y fun i => (hy i).trans (hcr i).le) I
  rw [Finsupp.prod_fintype I _ (by simp)]
  simpa [hcr] using h

end Multi

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
