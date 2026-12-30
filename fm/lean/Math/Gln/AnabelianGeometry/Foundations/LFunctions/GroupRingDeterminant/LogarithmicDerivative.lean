import Gln.AnabelianGeometry.Foundations.LinearAlgebra.Traces.PowerSumsOfRoots
noncomputable section
open Classical Matrix PowerSeries
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.LogarithmicDerivative
variable {k : Type} [Field k]
def IsNegLogDerivative (D : Polynomial k) (s : k⟦X⟧) : Prop := D.coeff 0 = 1 ∧ coeff 0 s = 0 ∧ ((Polynomial.X * D.derivative : Polynomial k) : k⟦X⟧) = -(D * s)
theorem IsNegLogDerivative.mul {D E : Polynomial k} {s t} (h : IsNegLogDerivative D s) (h' : IsNegLogDerivative E t) : IsNegLogDerivative (D * E) (s + t) := by
  refine ⟨by simp [h.1, h'.1], by rw [map_add, h.2.1, h'.2.1, add_zero], ?_⟩
  have a := h.2.2
  have b := h'.2.2
  rw [Polynomial.derivative_mul]
  push_cast at a b ⊢
  linear_combination (E : k⟦X⟧) * a + (D : k⟦X⟧) * b
theorem isNegLogDerivative_one : IsNegLogDerivative (1 : Polynomial k) 0 := ⟨by simp, by simp, by simp⟩
theorem isNegLogDerivative_prod {ι : Type} (S : Finset ι) (D : ι → Polynomial k) (s : ι → k⟦X⟧) (h : ∀ i ∈ S, IsNegLogDerivative (D i) (s i)) : IsNegLogDerivative (∏ i ∈ S, D i) (∑ i ∈ S, s i) := by
  induction S using Finset.induction_on with
  | empty => exact isNegLogDerivative_one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))
theorem IsNegLogDerivative.uq [CharZero k] {D E : Polynomial k} {s t} (h : IsNegLogDerivative D s) (h' : IsNegLogDerivative E t) (n : ℕ) (hn : ∀ j < n, 1 ≤ j → coeff j s = coeff j t) :
    Polynomial.X ^ n ∣ D - E := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j
  rw [Polynomial.coeff_sub, sub_eq_zero]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  rcases j with _ | j
  · rw [h.1, h'.1]
  have a := congrArg (coeff (j + 1)) h.2.2
  have b := congrArg (coeff (j + 1)) h'.2.2
  rw [Polynomial.coeff_coe, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, map_neg, coeff_mul] at a b
  refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero j) ?_
  rw [a, b, neg_inj]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h0 : p.2 = 0
  · rw [h0, h.2.1, h'.2.1, mul_zero, mul_zero]
  · rw [Polynomial.coeff_coe, Polynomial.coeff_coe, ih _ (by omega) (by omega), hn _ (by omega) (by omega)]
def sr (r : ℕ) (t : ℕ → k) : k⟦X⟧ := mk fun j => if r ∣ j ∧ j ≠ 0 then r * t (j / r) else 0
theorem isNegLogDerivative_expand_linear (r : ℕ) (hr : 1 ≤ r) (b : k) : IsNegLogDerivative (Polynomial.expand k r (1 - Polynomial.C b * Polynomial.X)) (sr r (b ^ ·)) := by
  refine ⟨by rw [Polynomial.coeff_expand hr]; simp, by simp [sr], ?_⟩
  have e : sr r (b ^ ·) = X ^ r * (C (r * b) + C b * sr r (b ^ ·)) := by
    ext j
    rw [coeff_X_pow_mul']
    split_ifs with h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      have : r ≠ 0 := by omega
      rw [Nat.add_sub_cancel_left, map_add, coeff_C_mul, coeff_C]
      by_cases h0 : i = 0
      · simp [sr, h0, this, Nat.div_self hr]
      · by_cases h1 : r ∣ i <;> simp [sr, h0, h1, Nat.add_div_left _ hr, pow_succ]
        ring
    · rw [sr, coeff_mk, if_neg fun h' => h (Nat.le_of_dvd (Nat.pos_of_ne_zero h'.2) h'.1)]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [map_mul] at e
  simp only [map_sub, map_one, map_mul, Polynomial.expand_C, Polynomial.expand_X, Polynomial.derivative_one, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow, Nat.add_sub_cancel]
  push_cast at e ⊢
  linear_combination e
theorem ld_expand_reverse_prod_X_sub_C (r : ℕ) (hr : 1 ≤ r) (B : Multiset k) :
    IsNegLogDerivative (Polynomial.expand k r (B.map fun b => Polynomial.X - Polynomial.C b).prod.reverse) (sr r fun j => (B.map (· ^ j)).sum) := by
  induction B using Multiset.induction_on with
  | empty =>
    convert isNegLogDerivative_one
    · simp [Polynomial.reverse]
    · ext; simp [sr]
  | cons a B ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, map_mul]
    convert (isNegLogDerivative_expand_linear r hr a).mul ih using 1
    · congr 2
      rw [Polynomial.reverse, Polynomial.natDegree_X_sub_C, Polynomial.reflect_sub]; simp
    · ext j; simp only [sr, map_add, coeff_mk, Multiset.map_cons, Multiset.sum_cons]; split_ifs <;> ring
variable [IsAlgClosed k] [CharZero k] {a c d : Type} [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
theorem isNegLogDerivative_expand_charpolyRev (r : ℕ) (hr : 1 ≤ r) (B : Matrix d d k) : IsNegLogDerivative (Polynomial.expand k r B.charpolyRev) (sr r fun j => (B ^ j).trace) := by
  convert ld_expand_reverse_prod_X_sub_C r hr B.charpoly.roots using 1
  · rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic B.charpoly_monic, reverse_charpoly]
  · ext j; simp only [sr, coeff_mk]
    split_ifs with h
    · rw [TracePowRoots.trace_pow_roots B _ (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1) hr)]
    · rfl
theorem main {ι : Type} (s : ι → Prop) (dg : ι → ℕ) (B : ι → Matrix d d k) (hf : ∀ n, {o | s o ∧ dg o < n}.Finite) (h0 : ∀ o, s o → 1 ≤ dg o)
    (r : ℕ) (hr : 1 ≤ r) (hd : ∀ o, s o → r ∣ dg o) (A : Matrix a a k) (C : Matrix c c k)
    (h : ∀ j, 1 ≤ j → ∑ᶠ (o : ι) (_ : s o ∧ dg o ∣ r * j), (dg o : k) * (B o ^ (r * j / dg o)).trace = r * ((C ^ j).trace - (A ^ j).trace)) (n : ℕ) :
    Polynomial.X ^ n ∣ Polynomial.expand k r A.charpolyRev * (∏ᶠ (o : ι) (_ : s o ∧ dg o < n), Polynomial.expand k (dg o) (B o).charpolyRev) -
      Polynomial.expand k r C.charpolyRev := by
  show _ ∣ _ * (∏ᶠ o ∈ {o | s o ∧ dg o < n}, _) - _
  rw [finprod_mem_eq_finite_toFinset_prod _ (hf n)]
  refine ((isNegLogDerivative_expand_charpolyRev r hr A).mul (isNegLogDerivative_prod _ _ _ fun o ho => isNegLogDerivative_expand_charpolyRev _ (h0 o ((hf n).mem_toFinset.1 ho).1) (B o))).uq (isNegLogDerivative_expand_charpolyRev r hr C) n fun j hj h1 => ?_
  have j0 : j ≠ 0 := by omega
  simp only [map_add, map_sum, sr, coeff_mk, j0, ne_eq, not_false_iff, and_true]
  by_cases hrj : r ∣ j
  · obtain ⟨j, rfl⟩ := hrj
    have := h j (Nat.pos_of_ne_zero fun e => j0 (by simp [e]))
    have e : ∀ o, (s o ∧ dg o ∣ r * j) ↔ o ∈ (hf n).toFinset.filter fun o => dg o ∣ r * j := fun o => by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h => ⟨⟨h.1, (Nat.le_of_dvd h1 h.2).trans_lt hj⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    simp only [e] at this
    rw [finsum_mem_finset_eq_sum, Finset.sum_filter] at this
    simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hr, this]
    ring
  · simp only [hrj, if_false, zero_add]
    exact Finset.sum_eq_zero fun o ho => if_neg fun h => hrj ((hd o ((hf n).mem_toFinset.1 ho).1).trans h)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.LogarithmicDerivative
