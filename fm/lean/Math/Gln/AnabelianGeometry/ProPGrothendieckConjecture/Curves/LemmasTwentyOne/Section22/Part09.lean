import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open MvPolynomial
variable {K I J : Type} [Field K] {A : Subring K} {g : I → J → K} {d d' : ℝ} {a b : J → K}
theorem IsPolynomialOfDegreeLE₂.mono {A B : Set K} (h : IsPolynomialOfDegreeLE₂ A g d a) (h1 : A ⊆ B) (h2 : d ≤ d') : IsPolynomialOfDegreeLE₂ B g d' a := h.imp fun _ o => ⟨fun m => h1 (o.1 m), o.2.1.trans h2, o.2.2⟩
theorem IsPolynomialOfDegreeLE₂.le {A : Set K} (h : IsPolynomialOfDegreeLE₂ A g d a) (h2 : d ≤ d') : IsPolynomialOfDegreeLE₂ A g d' a := h.mono subset_rfl h2
theorem IsPolynomialOfDegreeLE₂.nonneg {A : Set K} (h : IsPolynomialOfDegreeLE₂ A g d a) : 0 ≤ d := h.elim fun _ o => (Nat.cast_nonneg _).trans o.2.1
theorem isPolynomialOfDegreeLE_const {c : K} (hc : c ∈ A) (hd : 0 ≤ d) : IsPolynomialOfDegreeLE₂ A g d fun _ => c := by
  classical
  refine ⟨C c, fun m => ?_, by simpa, by simp⟩
  rw [coeff_C]; split_ifs; exacts [hc, A.zero_mem]
theorem isPolynomialOfDegreeLE_variable (i : I) : IsPolynomialOfDegreeLE₂ A g 1 (g i) := by
  classical
  refine ⟨X i, fun m => ?_, by simp, by simp⟩
  rw [coeff_X']; split_ifs; exacts [A.one_mem, A.zero_mem]
theorem IsPolynomialOfDegreeLE₂.add (h : IsPolynomialOfDegreeLE₂ A g d a) (h' : IsPolynomialOfDegreeLE₂ A g d b) : IsPolynomialOfDegreeLE₂ A g d (a + b) := by
  obtain ⟨G, h1, h2, h3⟩ := h; obtain ⟨H, k1, k2, k3⟩ := h'
  refine ⟨G + H, fun m => by (first | (unfold MvPolynomial.coeff at *; (rw [coeff_add])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_add])) | ((first | rewrite [coeff_add] | (unfold MvPolynomial.coeff; rewrite [coeff_add]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_add]) | (have hh_ := coeff_add; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_add; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_add] | simp only [coeff_add] | skip); (try with_reducible rfl))); exact A.add_mem (h1 m) (k1 m), ?_, fun j => by simp [h3, k3]⟩
  refine le_trans (Nat.cast_le.2 (totalDegree_add G H)) ?_
  rw [Nat.cast_max]; exact max_le h2 k2
theorem IsPolynomialOfDegreeLE₂.mul (h : IsPolynomialOfDegreeLE₂ A g d a) (h' : IsPolynomialOfDegreeLE₂ A g d' b) : IsPolynomialOfDegreeLE₂ A g (d + d') (a * b) := by
  classical
  obtain ⟨G, h1, h2, h3⟩ := h; obtain ⟨H, k1, k2, k3⟩ := h'
  refine ⟨G * H, fun m => by rw [coeff_mul]; exact A.sum_mem fun _ _ => A.mul_mem (h1 _) (k1 _), ?_, fun j => by simp [h3, k3]⟩
  refine le_trans (Nat.cast_le.2 (totalDegree_mul G H)) ?_
  rw [Nat.cast_add]; exact add_le_add h2 k2
theorem IsPolynomialOfDegreeLE₂.smul (h : IsPolynomialOfDegreeLE₂ A g d a) {c : K} (hc : c ∈ A) : IsPolynomialOfDegreeLE₂ A g d (c • a) := by
  exact ((isPolynomialOfDegreeLE_const (g := g) hc le_rfl).mul h).le (zero_add d).le
theorem IsPolynomialOfDegreeLE₂.neg (h : IsPolynomialOfDegreeLE₂ A g d a) : IsPolynomialOfDegreeLE₂ A g d (-a) := by simpa using h.smul (A.neg_mem A.one_mem)
theorem IsPolynomialOfDegreeLE₂.sub (h : IsPolynomialOfDegreeLE₂ A g d a) (h' : IsPolynomialOfDegreeLE₂ A g d b) : IsPolynomialOfDegreeLE₂ A g d (a - b) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem IsPolynomialOfDegreeLE₂.pow (h : IsPolynomialOfDegreeLE₂ A g d a) (n : ℕ) : IsPolynomialOfDegreeLE₂ A g (n * d) (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isPolynomialOfDegreeLE_const A.one_mem (by simp)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h
theorem isPolynomialOfDegreeLE_sum {T : Type} (s : Finset T) {f : T → J → K} (hd : 0 ≤ d) (h : ∀ t ∈ s, IsPolynomialOfDegreeLE₂ A g d (f t)) : IsPolynomialOfDegreeLE₂ A g d (∑ t ∈ s, f t) :=
  Finset.sum_induction f _ (fun _ _ => IsPolynomialOfDegreeLE₂.add) (isPolynomialOfDegreeLE_const A.zero_mem hd) h
theorem isPolynomialOfDegreeLE_prod {T : Type} (s : Finset T) {f : T → J → K} {e : T → ℝ} (h : ∀ t ∈ s, IsPolynomialOfDegreeLE₂ A g (e t) (f t)) : IsPolynomialOfDegreeLE₂ A g (∑ t ∈ s, e t) (∏ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isPolynomialOfDegreeLE_const A.one_mem (by simp)
  | insert t s ht ih => rw [Finset.sum_insert ht, Finset.prod_insert ht]; exact (h t (by simp)).mul (ih fun u hu => h u (by simp [hu]))
theorem IsPolynomialOfDegreeLE₂.eq {A : Set K} (h : IsPolynomialOfDegreeLE₂ A g d a) : ∃ (s : Finset (I →₀ ℕ)) (c : (I →₀ ℕ) → K), a = ∑ m ∈ s, c m • ∏ i ∈ m.support, g i ^ m i ∧ ∀ m ∈ s, c m ∈ A ∧ ((∑ i ∈ m.support, m i : ℕ) : ℝ) ≤ d := by
  obtain ⟨G, h1, h2, h3⟩ := h
  refine ⟨G.support, G.coeff, funext fun j => by simp [h3, eval_eq], fun m hm => ⟨h1 m, le_trans (Nat.cast_le.2 ?_) h2⟩⟩
  exact le_totalDegree hm
theorem IsPolynomialOfDegreeLE₂.comp {I' : Type} {g' : I' → J → K} (h : IsPolynomialOfDegreeLE₂ A g d a) (h0 : 0 ≤ d') (hg : ∀ i, IsPolynomialOfDegreeLE₂ A g' d' (g i)) : IsPolynomialOfDegreeLE₂ A g' (d * d') a := by
  have d0 := h.nonneg
  obtain ⟨s, c, rfl, hs⟩ := h.eq
  refine isPolynomialOfDegreeLE_sum _ (by positivity) fun m hm => ((isPolynomialOfDegreeLE_prod _ fun i _ => (hg i).pow (m i)).smul (hs m hm).1).le ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum]; exact mul_le_mul_of_nonneg_right (hs m hm).2 h0
theorem isPolynomialOfDegreeLE_monomial (m : I →₀ ℕ) : IsPolynomialOfDegreeLE₂ A g ((∑ i ∈ m.support, m i : ℕ) : ℝ) (∏ i ∈ m.support, g i ^ m i) := by
  simpa using isPolynomialOfDegreeLE_prod m.support fun i _ => (isPolynomialOfDegreeLE_variable (A := A) (g := g) i).pow (m i)
end ProPGrothendieck.CurveTowers.U.V
