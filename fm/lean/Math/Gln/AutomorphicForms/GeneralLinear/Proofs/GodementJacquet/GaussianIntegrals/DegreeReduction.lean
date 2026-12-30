import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GaussianIntegrals.GramSchmidt

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GramSchmidtReduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}
open MvPolynomial

theorem ev_add (P Q : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) : evM (P + Q) x = evM P x + evM Q x := map_add _ _ _
theorem ev_mul (P Q : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) : evM (P * Q) x = evM P x * evM Q x := map_mul _ _ _
theorem ev_sub (P Q : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) : evM (P - Q) x = evM P x - evM Q x := map_sub _ _ _
theorem ev_sum {ι : Type} (s : Finset ι) (P : ι → Pol n) (x : Matrix (Fin n) (Fin n) ℝ) :
    evM (∑ i ∈ s, P i) x = ∑ i ∈ s, evM (P i) x := map_sum _ _ _
theorem ev_X (p : Fin n × Fin n) (x : Matrix (Fin n) (Fin n) ℝ) : evM (X p) x = (x p.1 p.2 : ℂ) := eval_X _
theorem ev_zero (x : Matrix (Fin n) (Fin n) ℝ) : evM (0 : Pol n) x = 0 := map_zero _
theorem ev_one (x : Matrix (Fin n) (Fin n) ℝ) : evM (1 : Pol n) x = 1 := map_one _

abbrev A0 (l : Fin n) : Subalgebra ℂ (Pol n) := supported ℂ {p : Fin n × Fin n | p.1 ≠ l}

def rel (l a b : Fin n) : Pol n := (if a = b then 1 else 0) - ∑ i ∈ Finset.univ.erase l, X (i, a) * X (i, b)

theorem rel_mem (l a b : Fin n) : rel l a b ∈ A0 l := by
  refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun i hi => ?_)
  · split_ifs
    · exact one_mem _
    · exact zero_mem _
  · have h := Finset.ne_of_mem_erase hi
    exact mul_mem (X_mem_supported.2 h) (X_mem_supported.2 h)

theorem rel_ev (l a b : Fin n) {o : GL (Fin n) ℝ} (ho : transposeInverse₃ o = o) :
    evM (rel l a b) o.val = (o.val l a : ℂ) * (o.val l b : ℂ) := by
  have h := congrFun (congrFun (GramSchmidtColumns.orth ho) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.transpose_apply, Matrix.map_apply, ofRealHom_eq_coe] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at h
  unfold rel
  rw [ev_sub, ev_sum]
  simp only [ev_mul, ev_X]
  have e : evM (if a = b then (1 : Pol n) else 0) o.val = if a = b then 1 else 0 := by
    split_ifs
    · exact ev_one _
    · exact ev_zero _
  rw [e, ← h]; ring

theorem red (l : Fin n) (P : Pol n) : ∃ (Q₀ : Pol n) (Q : Fin n → Pol n), Q₀ ∈ A0 l ∧ (∀ a, Q a ∈ A0 l) ∧
    ∀ o : GL (Fin n) ℝ, transposeInverse₃ o = o → evM P o.val = evM (Q₀ + ∑ a, Q a * X (l, a)) o.val := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c, 0, Subalgebra.algebraMap_mem _ c, fun _ => zero_mem _, fun o _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨Q₀, Q, h0, hQ, he⟩ := hp
    obtain ⟨Q₀', Q', h0', hQ', he'⟩ := hq
    refine ⟨Q₀ + Q₀', fun a => Q a + Q' a, add_mem h0 h0', fun a => add_mem (hQ a) (hQ' a), fun o ho => ?_⟩
    rw [ev_add, he o ho, he' o ho]
    simp only [ev_add, ev_sum, ev_mul, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p s hp =>
    obtain ⟨Q₀, Q, h0, hQ, he⟩ := hp
    obtain ⟨i, b⟩ := s
    by_cases hi : i = l
    · subst hi
      refine ⟨∑ a, Q a * rel i a b, fun a => if a = b then Q₀ else 0,
        Subalgebra.sum_mem _ fun a _ => mul_mem (hQ a) (rel_mem i a b), fun a => ?_, fun o ho => ?_⟩
      · show (if a = b then Q₀ else 0) ∈ A0 i
        split_ifs
        · exact h0
        · exact zero_mem _
      · rw [ev_mul, he o ho]
        simp only [ev_add, ev_sum, ev_mul, ev_X, rel_ev i _ b ho]
        have : ∀ a, evM (if a = b then Q₀ else 0) o.val * (o.val i a : ℂ) =
            if a = b then evM Q₀ o.val * (o.val i b : ℂ) else 0 := fun a => by
          split_ifs with h
          · rw [h]
          · rw [ev_zero, zero_mul]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, add_mul, Finset.sum_mul]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
    · refine ⟨Q₀ * X (i, b), fun a => Q a * X (i, b), mul_mem h0 (X_mem_supported.2 hi),
        fun a => mul_mem (hQ a) (X_mem_supported.2 hi), fun o ho => ?_⟩
      rw [ev_mul, he o ho]
      simp only [ev_add, ev_sum, ev_mul, add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring

theorem a0_zero {l : Fin n} {Q : Pol n} (h : Q ∈ A0 l) {d : Fin n × Fin n →₀ ℕ} (hd : d ∈ Q.support) (a : Fin n) :
    d (l, a) = 0 := by
  by_contra hne
  have : (l, a) ∈ Q.vars := (mem_vars_iff_mem_support _).2 ⟨d, hd, Finsupp.mem_support_iff.2 hne⟩
  exact (mem_supported.1 h (Finset.mem_coe.2 this)) rfl

theorem exists_polynomial_row_degree_le_one (l : Fin n) (P : Pol n) : ∃ P₁ : Pol n, (∀ o : GL (Fin n) ℝ, transposeInverse₃ o = o → evM P₁ o.val = evM P o.val) ∧
    ∀ d ∈ P₁.support, ∑ a, d (l, a) ≤ 1 := by
  obtain ⟨Q₀, Q, h0, hQ, he⟩ := red l P
  refine ⟨_, fun o ho => (he o ho).symm, fun d hd => ?_⟩
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · rw [Finset.sum_eq_zero fun a _ => a0_zero h0 h a]; exact zero_le_one
  · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 (support_sum h)
    rw [support_mul_X, Finset.mem_map] at ha
    obtain ⟨d', hd', rfl⟩ := ha
    have : ∀ a', (addRightEmbedding (Finsupp.single (l, a) 1) d') (l, a') = if a = a' then 1 else 0 := fun a' => by
      simp [a0_zero (hQ a) hd' a', Finsupp.single_apply]
    rw [Finset.sum_congr rfl fun a' _ => this a']; simp

end GeneralLinearForms.GodementJacquet.GramSchmidtReduction
