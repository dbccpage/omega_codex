import Gln.AnabelianGeometry.Foundations.Curves.Nets.BihomogeneousZeros

namespace PadicSections
namespace G

variable {k : Type} [Field k]

theorem natDegree_le_and_coeff_linear_pow (a b : k) (n : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n).natDegree ≤ n ∧
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n).coeff n = a ^ n := by
  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    Polynomial.natDegree_linear_le
  refine ⟨?_, ?_⟩
  · simpa using Polynomial.natDegree_pow_le_of_le n h1
  · have := Polynomial.coeff_pow_of_natDegree_le (m := n) h1
    simpa using this

theorem natDegree_le_and_coeff_mul_three (p q r : Polynomial k) (i j l : ℕ) (hp : p.natDegree ≤ i)
    (hq : q.natDegree ≤ j) (hr : r.natDegree ≤ l) :
    (p * q * r).natDegree ≤ i + j + l ∧ (p * q * r).coeff (i + j + l) = p.coeff i * q.coeff j * r.coeff l := by
  have hpq : (p * q).natDegree ≤ i + j := Polynomial.natDegree_mul_le_of_le hp hq
  refine ⟨Polynomial.natDegree_mul_le_of_le hpq hr, ?_⟩
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hpq hr, Polynomial.coeff_mul_add_eq_of_natDegree_le hp hq]

theorem polynomial_eval_aeval_ternary (G : MvPolynomial (Fin 3) k) (g : Fin 3 → Polynomial k) (s : k) :
    (MvPolynomial.aeval g G).eval s = MvPolynomial.eval (fun i => (g i).eval s) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_aeval_line_monomial (c : k) (m : Fin 3 →₀ ℕ) (P v : Fin 3 → k) :
    (MvPolynomial.aeval (fun i => Polynomial.C (P i) * Polynomial.X + Polynomial.C (v i))
        (MvPolynomial.monomial m c)).natDegree ≤ m 0 + m 1 + m 2 ∧
    (MvPolynomial.aeval (fun i => Polynomial.C (P i) * Polynomial.X + Polynomial.C (v i))
        (MvPolynomial.monomial m c)).coeff (m 0 + m 1 + m 2) = c * ∏ i, P i ^ m i := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three]
  obtain ⟨a0, b0⟩ := natDegree_le_and_coeff_linear_pow (P 0) (v 0) (m 0)
  obtain ⟨a1, b1⟩ := natDegree_le_and_coeff_linear_pow (P 1) (v 1) (m 1)
  obtain ⟨a2, b2⟩ := natDegree_le_and_coeff_linear_pow (P 2) (v 2) (m 2)
  obtain ⟨h1, h2⟩ := natDegree_le_and_coeff_mul_three _ _ _ _ _ _ a0 a1 a2
  refine ⟨(Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_C c).le h1).trans (by simp), ?_⟩
  rw [Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, h2, b0, b1, b2]

theorem natDegree_le_and_coeff_aeval_line (G : MvPolynomial (Fin 3) k) (d : ℕ) (hG : G.IsHomogeneous d) (P v : Fin 3 → k) :
    (MvPolynomial.aeval (fun i => Polynomial.C (P i) * Polynomial.X + Polynomial.C (v i)) G).natDegree ≤ d ∧
    (MvPolynomial.aeval (fun i => Polynomial.C (P i) * Polynomial.X + Polynomial.C (v i)) G).coeff d
      = MvPolynomial.eval P G := by
  have hs : ∀ m ∈ G.support, d = m 0 + m 1 + m 2 := by
    intro m hm
    rw [hG.degree_eq_sum_deg_support hm,
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi), Fin.sum_univ_three]
  have hq : MvPolynomial.aeval (fun i => Polynomial.C (P i) * Polynomial.X + Polynomial.C (v i)) G
      = ∑ m ∈ G.support, MvPolynomial.aeval (fun i => Polynomial.C (P i) * Polynomial.X + Polynomial.C (v i))
          (MvPolynomial.monomial m (G.coeff m)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  rw [hq, MvPolynomial.eval_eq']
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_), ?_⟩
  · rw [hs m hm]; exact (coeff_aeval_line_monomial _ m P v).1
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [hs m hm]; exact (coeff_aeval_line_monomial _ m P v).2

theorem eval_smul_ternary_form (G : MvPolynomial (Fin 3) k) (d : ℕ) (hG : G.IsHomogeneous d) (c : k) (v : Fin 3 → k) :
    MvPolynomial.eval (c • v) G = c ^ d * MvPolynomial.eval v G := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hs : d = ∑ i, m i := by
    rw [hG.degree_eq_sum_deg_support hm,
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hs]
  ring

theorem ternaryFormVanishesAt_mk_iff (G : MvPolynomial (Fin 3) k) (d : ℕ) (hG : G.IsHomogeneous d) (v : Fin 3 → k)
    (hv : v ≠ 0) : TernaryFormVanishesAt G (Projectivization.mk k v hv) ↔ MvPolynomial.eval v G = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) v hv
  unfold TernaryFormVanishesAt
  rw [← ha, Units.smul_def, eval_smul_ternary_form G d hG, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero _ a.ne_zero), fun h => Or.inr h⟩

theorem infinite_ternaryFormVanishesAt [IsAlgClosed k] (G : MvPolynomial (Fin 3) k) (d : ℕ) (hd : 1 ≤ d)
    (hG : G.IsHomogeneous d) (hG0 : G ≠ 0) : {s : NetPlanePoint k | TernaryFormVanishesAt G s}.Infinite := by
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → k, MvPolynomial.eval P G ≠ 0 := by
    by_contra h
    push Not at h
    exact hG0 (hG.eq_zero_of_forall_eval_eq_zero h)
  obtain ⟨i, hi⟩ : ∃ i, P i ≠ 0 := by
    by_contra h
    push Not at h
    apply hP
    have h0 : P = (0 : k) • P := by funext t; simp [h t]
    rw [h0, eval_smul_ternary_form G d hG, zero_pow (by omega), zero_mul]
  have hij : i + 1 ≠ i := by fin_cases i <;> decide
  have hil : i + 2 ≠ i := by fin_cases i <;> decide
  have hjl : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  let w : k → Fin 3 → k := fun t j => if j = i + 1 then 1 else if j = i + 2 then t else 0
  let q : k → Polynomial k := fun t =>
    MvPolynomial.aeval (fun j => Polynomial.C (P j) * Polynomial.X + Polynomial.C (w t j)) G
  have hroot : ∀ t, ∃ r, (q t).IsRoot r := by
    intro t
    obtain ⟨h1, h2⟩ := natDegree_le_and_coeff_aeval_line G d hG P (w t)
    have hne : (q t).coeff d ≠ 0 := by simpa [q, h2] using hP
    have hnd : (q t).natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 hne
    have hq0 : q t ≠ 0 := fun h => hne (by rw [h, Polynomial.coeff_zero])
    apply IsAlgClosed.exists_root
    rw [Polynomial.degree_eq_natDegree hq0, hnd]
    exact_mod_cast (by omega : d ≠ 0)
  choose r hr using hroot
  let u : k → Fin 3 → k := fun t j => P j * r t + w t j
  have hu : ∀ t, u t ≠ 0 := by
    intro t h
    have e1 := congrFun h i
    have e2 := congrFun h (i + 1)
    simp only [u, w, if_neg hij.symm, if_neg hil.symm, ↓reduceIte, Pi.zero_apply, add_zero] at e1 e2
    have : r t = 0 := (mul_eq_zero.mp e1).resolve_left hi
    rw [this, mul_zero, zero_add] at e2
    exact one_ne_zero e2
  refine Set.infinite_of_injective_forall_mem (f := fun t => Projectivization.mk k (u t) (hu t)) ?_ ?_
  · intro t t' h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).1 h
    have e1 := congrFun ha i
    have e2 := congrFun ha (i + 1)
    have e3 := congrFun ha (i + 2)
    simp only [u, w, Units.smul_def, Pi.smul_apply, smul_eq_mul, if_neg hij.symm, if_neg hil.symm,
      ↓reduceIte, if_neg hjl.symm, add_zero] at e1 e2 e3
    have hr : (a : k) * r t' = r t := by
      have := e1; rw [mul_left_comm] at this; exact mul_left_cancel₀ hi this
    have ha1 : (a : k) = 1 := by linear_combination e2 - P (i + 1) * hr
    linear_combination -e3 + P (i + 2) * hr + t' * ha1
  · intro t
    show TernaryFormVanishesAt G _
    rw [ternaryFormVanishesAt_mk_iff G d hG]
    have := (hr t).eq_zero
    rw [polynomial_eval_aeval_ternary] at this
    convert this using 3
    funext j
    simp only [u, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

end G
end PadicSections
