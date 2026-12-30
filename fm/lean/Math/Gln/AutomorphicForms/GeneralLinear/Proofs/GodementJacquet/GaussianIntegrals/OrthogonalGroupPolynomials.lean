import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GaussianIntegrals.DegreeReduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GramSchmidtReduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}
open MvPolynomial

def sg (b : Bool) : ℝˣ := if b then -1 else 1
def sc (b : Bool) : ℂ := (((sg b : ℝˣ) : ℝ) : ℂ)
def D (d : Fin n × Fin n →₀ ℕ) (i : Fin n) : ℕ := ∑ a, d (i, a)
def mo (d : Fin n × Fin n →₀ ℕ) (x : Matrix (Fin n) (Fin n) ℝ) : ℂ := ∏ p : Fin n × Fin n, (x p.1 p.2 : ℂ) ^ d p

theorem ev_eq (P : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) : evM P x = ∑ d ∈ P.support, P.coeff d * mo d x := eval_eq' _ _

theorem ev_mon (d : Fin n × Fin n →₀ ℕ) (c : ℂ) (x : Matrix (Fin n) (Fin n) ℝ) : evM (monomial d c) x = c * mo d x := by
  unfold evM mo
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

theorem transposeInv_sign_mul_orthogonal (e : Fin n → Bool) {o : GL (Fin n) ℝ} (ho : transposeInverse₃ o = o) :
    transposeInverse₃ (dg (fun i => sg (e i)) * o) = dg (fun i => sg (e i)) * o := by
  have h1 : o.invᵀ = o.val := congrArg Units.val ho
  refine Units.ext ?_
  show (o.inv * (diagonal fun i => (((sg (e i))⁻¹ : ℝˣ) : ℝ)))ᵀ = (diagonal fun i => ((sg (e i) : ℝˣ) : ℝ)) * o.val
  rw [transpose_mul, diagonal_transpose, h1]
  congr 2; funext i; cases e i <;> simp [sg]

theorem mo_dg_sign_mul (d : Fin n × Fin n →₀ ℕ) (e : Fin n → Bool) (o : GL (Fin n) ℝ) :
    mo d (dg (fun i => sg (e i)) * o).val = (∏ i, sc (e i) ^ D d i) * mo d o.val := by
  unfold mo D
  have : ∀ p : Fin n × Fin n, (((dg (fun i => sg (e i)) * o).val p.1 p.2 : ℝ) : ℂ) = sc (e p.1) * (o.val p.1 p.2 : ℂ) := fun p => by
    rw [Units.val_mul]; simp only [dg, Matrix.diagonal_mul]; push_cast; rfl
  simp_rw [this, mul_pow, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun a => d (i, a)) (sc (e i))

theorem sc_sq (b : Bool) : sc b * sc b = 1 := by cases b <;> simp [sc, sg]

theorem sum_sc (k : ℕ) : ∑ b : Bool, sc b ^ k = if Even k then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [sc, sg, if_true, Bool.false_eq_true, if_false, Units.val_neg, Units.val_one, ofReal_neg, ofReal_one, one_pow]
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; norm_num

theorem key (ε : ℕ → ℕ) (P : Pol n) (o : GL (Fin n) ℝ)
    (hS : ∀ e : Fin n → Bool, evM P (dg (fun i => sg (e i)) * o).val = (∏ i : Fin n, sc (e i) ^ ε i) * evM P o.val) :
    (2 : ℂ) ^ n * evM P o.val =
      ∑ d ∈ P.support, P.coeff d * mo d o.val * ∏ i : Fin n, (if Even (ε i + D d i) then 2 else 0) := by
  have h1 : ∀ e : Fin n → Bool, (∏ i : Fin n, sc (e i) ^ ε i) * evM P (dg (fun i => sg (e i)) * o).val = evM P o.val := by
    intro e
    rw [hS e, ← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
    intro i _
    rw [← mul_pow, sc_sq, one_pow]
  have h2 : ∑ e : Fin n → Bool, (∏ i : Fin n, sc (e i) ^ ε i) * evM P (dg (fun i => sg (e i)) * o).val =
      (2 : ℂ) ^ n * evM P o.val := by
    simp_rw [h1]; simp
  rw [← h2]
  simp_rw [ev_eq P (dg _ * o).val, mo_dg_sign_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have : ∀ e : Fin n → Bool, (∏ i : Fin n, sc (e i) ^ ε i) * (P.coeff d * ((∏ i, sc (e i) ^ D d i) * mo d o.val)) =
      P.coeff d * mo d o.val * ∏ i : Fin n, sc (e i) ^ (ε i + D d i) := by
    intro e; simp_rw [pow_add, Finset.prod_mul_distrib]; ring
  simp_rw [this]
  rw [← Finset.mul_sum]
  congr 1
  have h3 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) (fun i b => sc b ^ (ε i + D d i))
  rw [Fintype.piFinset_univ] at h3
  rw [← h3]
  exact Finset.prod_congr rfl fun i _ => sum_sc _

theorem filt (ε : ℕ → ℕ) (P : Pol n) : ∃ Q : Pol n, (∀ d ∈ Q.support, d ∈ P.support ∧ ∀ i : Fin n, Even (ε i + D d i)) ∧
    ∀ o : GL (Fin n) ℝ, (∀ e : Fin n → Bool, evM P (dg (fun i => sg (e i)) * o).val =
      (∏ i : Fin n, sc (e i) ^ ε i) * evM P o.val) → evM Q o.val = evM P o.val := by
  refine ⟨∑ d ∈ P.support.filter (fun d => ∀ i : Fin n, Even (ε i + D d i)), monomial d (P.coeff d), fun d hd => ?_,
    fun o hS => ?_⟩
  · obtain ⟨d', hd', h⟩ := Finset.mem_biUnion.1 (support_sum hd)
    have := Finset.mem_singleton.1 (support_monomial_subset h)
    subst this
    exact Finset.mem_filter.1 hd'
  · have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    refine mul_left_cancel₀ h2 ?_
    rw [key ε P o hS, GramSchmidtReduction.ev_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rw [ev_mon, Finset.prod_congr rfl fun i _ => if_pos (h i)]
      simp; ring
    · obtain ⟨i, hi⟩ := not_forall.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]

theorem main : OrthogonalPolynomialLastRowFree := by
  intro n ε P hε hS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨P, fun _ _ => rfl, fun d _ i => i.elim0⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨P₁, h1, h2⟩ := exists_polynomial_row_degree_le_one l P
  obtain ⟨Q, hQ, hQe⟩ := filt ε P₁
  refine ⟨Q, fun o ho => ?_, fun d hd i => ⟨(hQ d hd).2 i, fun hi a => ?_⟩⟩
  · rw [← h1 o ho]
    refine hQe o fun e => ?_
    rw [h1 _ (transposeInv_sign_mul_orthogonal e ho), h1 o ho]
    exact hS (fun i => sg (e i)) o (fun i => by cases e i <;> simp [sg]) ho
  · have hil : i = l := Fin.ext (by show i.val = n - 1; omega)
    subst hil
    have e1 : Even (D d l) := by
      have := (hQ d hd).2 l
      exact (Nat.even_add.1 this).1 hε
    have e2 : D d l ≤ 1 := h2 d (hQ d hd).1
    have e3 : D d l = 0 := by
      obtain ⟨r, hr⟩ := e1; omega
    exact Finset.sum_eq_zero_iff.1 e3 a (Finset.mem_univ a)

end GeneralLinearForms.GodementJacquet.GramSchmidtReduction
