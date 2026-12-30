import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements

universe u

namespace PadicSections
namespace O

open Polynomial

noncomputable section

def FrobeniusRecursionPolynomial {k : Type u} [Field k] (Q : ℕ) (a : ℕ → k) : ℕ → k[X]
  | 0 => C (a 0) * X ^ Q
  | i + 1 => FrobeniusRecursionPolynomial Q a i ^ Q + C (a (i + 1)) * X ^ Q

theorem frobeniusRecursionPolynomial_natDegree {k : Type u} [Field k] (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → k)
    (ha : a 0 ≠ 0) (i : ℕ) : (FrobeniusRecursionPolynomial Q a i).natDegree = Q ^ (i + 1) := by
  induction i with
  | zero =>
    show (C (a 0) * X ^ Q).natDegree = Q ^ (0 + 1)
    rw [zero_add, pow_one]; exact natDegree_C_mul_X_pow Q _ ha
  | succ i ih =>
    show (FrobeniusRecursionPolynomial Q a i ^ Q + C (a (i + 1)) * X ^ Q).natDegree = Q ^ (i + 1 + 1)
    have h1 : (FrobeniusRecursionPolynomial Q a i ^ Q).natDegree = Q ^ (i + 1 + 1) := by
      rw [natDegree_pow, ih]; ring
    have h2 : (C (a (i + 1)) * X ^ Q).natDegree < (FrobeniusRecursionPolynomial Q a i ^ Q).natDegree := by
      rw [h1]
      calc (C (a (i + 1)) * X ^ Q).natDegree ≤ Q := natDegree_C_mul_X_pow_le _ _
        _ = Q ^ 1 := (pow_one Q).symm
        _ < Q ^ (i + 1 + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

theorem frobeniusRecursionPolynomial_dvd {k : Type u} [Field k] (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → k) (i : ℕ) :
    (X ^ 2 : k[X]) ∣ FrobeniusRecursionPolynomial Q a i := by
  have hX : (X ^ 2 : k[X]) ∣ X ^ Q := pow_dvd_pow X hQ
  induction i with
  | zero => exact dvd_mul_of_dvd_right hX _
  | succ i ih => exact dvd_add (dvd_pow ih (by omega)) (dvd_mul_of_dvd_right hX _)

theorem exists_ne_zero_frobeniusRecursion_eval_eq {k : Type u} [Field k] [IsAlgClosed k] (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → k)
    (ha : a 0 ≠ 0) (m : ℕ) : ∃ y : k, y ≠ 0 ∧ (FrobeniusRecursionPolynomial Q a m).eval y = y := by
  obtain ⟨G, hG⟩ := frobeniusRecursionPolynomial_dvd Q hQ a m
  have hT0 : (X * G - 1 : k[X]).eval 0 = -1 := by simp
  have hfac : FrobeniusRecursionPolynomial Q a m - X = X * (X * G - 1) := by rw [hG]; ring
  have hdeg : (X * G - 1 : k[X]).degree ≠ 0 := by
    intro h0
    have hn : (X * G - 1 : k[X]).natDegree = 0 := natDegree_eq_of_degree_eq_some h0
    have hlt : (X : k[X]).natDegree < (FrobeniusRecursionPolynomial Q a m).natDegree := by
      rw [natDegree_X, frobeniusRecursionPolynomial_natDegree Q hQ a ha m]
      exact Nat.one_lt_pow (by omega) (by omega)
    have h1 := natDegree_sub_eq_left_of_natDegree_lt hlt
    rw [hfac, frobeniusRecursionPolynomial_natDegree Q hQ a ha m] at h1
    have h2 := natDegree_mul_le (p := (X : k[X])) (q := X * G - 1)
    rw [natDegree_X, hn, h1] at h2
    have h3 : 1 < Q ^ (m + 1) := Nat.one_lt_pow (by omega) (by omega)
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨y, ?_, ?_⟩
  · rintro rfl
    have := hy.eq_zero
    rw [hT0] at this
    norm_num at this
  · have := congrArg (eval y) hfac
    rw [eval_sub, eval_X, eval_mul, eval_X, hy.eq_zero, mul_zero] at this
    exact sub_eq_zero.mp this

theorem span_induction_of_smul_mem {k V : Type u} [Field k] [AddCommGroup V] [Module k V] (S : Set V)
    (p : V → Prop) (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hb : ∀ (c : k) (e : V), e ∈ S → p (c • e)) : ∀ z ∈ Submodule.span k S, p z := by
  intro z hz
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hz
  exact Finset.sum_induction _ p hadd h0 (fun i _ => hb (f i) (g i) (g i).2)

theorem mem_span_image_Iio_iff_sum_range {k V : Type u} [Field k] [AddCommGroup V] [Module k V] (w : ℕ → V)
    (n : ℕ) (x : V) : x ∈ Submodule.span k (w '' Set.Iio n) ↔
      ∃ a : ℕ → k, x = ∑ i ∈ Finset.range n, a i • w i := by
  constructor
  · intro hx
    rw [Finsupp.mem_span_image_iff_linearCombination] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    refine ⟨l, ?_⟩
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset l (fun i hi => ?_) _ (fun i _ => zero_smul k (w i))
    exact Finset.mem_range.mpr (hl hi)
  · rintro ⟨a, rfl⟩
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
    exact Finset.mem_range.mp hi

theorem exists_mem_span_image_Iio_sup {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (w : ℕ → V) (W : Submodule k V) :
    ∃ n, w n ∈ Submodule.span k (w '' Set.Iio n) ⊔ W := by
  by_contra hne
  push Not at hne
  have key : ∀ j, j ≤ Module.finrank k ↥(Submodule.span k (w '' Set.Iio j) ⊔ W) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hle : Submodule.span k (w '' Set.Iio j) ⊔ W ≤
          Submodule.span k (w '' Set.Iio (j + 1)) ⊔ W :=
        sup_le_sup_right (Submodule.span_mono (Set.image_mono
          (Set.Iio_subset_Iio (Nat.le_succ j)))) W
      have hmem : w j ∈ Submodule.span k (w '' Set.Iio (j + 1)) ⊔ W :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨j, Nat.lt_succ_self j, rfl⟩)
      have hlt : Submodule.span k (w '' Set.Iio j) ⊔ W <
          Submodule.span k (w '' Set.Iio (j + 1)) ⊔ W :=
        lt_of_le_of_ne hle (fun h => hne j (by rw [h]; exact hmem))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have h1 := key (Module.finrank k V + 1)
  have h2 := Submodule.finrank_le (Submodule.span k (w '' Set.Iio (Module.finrank k V + 1)) ⊔ W)
  omega

end

end O
end PadicSections
