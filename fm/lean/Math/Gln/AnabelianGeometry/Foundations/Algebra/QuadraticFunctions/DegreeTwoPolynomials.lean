import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.ThirdDifference

namespace PadicSections.G.PolynomialMapDegreeDifferences

open PadicSections.G.ThirdDifferenceOperator PadicSections.G.ThetaVarieties MvPolynomial

variable {r : ℕ}

def HasDifferenceDegreeLE : ℕ → ((Fin r → ℤ) → ℤ) → Prop
  | 0, g => ∀ x a, g (x + a) = g x
  | n + 1, g => ∀ a, HasDifferenceDegreeLE n (fun x => g (x + a) - g x)

theorem hasDifferenceDegreeLE_add : ∀ (n : ℕ) {g h : (Fin r → ℤ) → ℤ}, HasDifferenceDegreeLE n g → HasDifferenceDegreeLE n h → HasDifferenceDegreeLE n (fun x => g x + h x)
  | 0, g, h, hg, hh => fun x a => by simp only [hg x a, hh x a]
  | n + 1, g, h, hg, hh => fun a => by
    have e : (fun x => (g (x + a) + h (x + a)) - (g x + h x)) =
        fun x => (g (x + a) - g x) + (h (x + a) - h x) := funext fun x => by ring
    show HasDifferenceDegreeLE n (fun x => (g (x + a) + h (x + a)) - (g x + h x))
    rw [e]; exact hasDifferenceDegreeLE_add n (hg a) (hh a)

theorem hasDifferenceDegreeLE_const_mul : ∀ (n : ℕ) (c : ℤ) {g : (Fin r → ℤ) → ℤ}, HasDifferenceDegreeLE n g → HasDifferenceDegreeLE n (fun x => c * g x)
  | 0, c, g, hg => fun x a => by simp only [hg x a]
  | n + 1, c, g, hg => fun a => by
    have e : (fun x => c * g (x + a) - c * g x) = fun x => c * (g (x + a) - g x) :=
      funext fun x => by ring
    show HasDifferenceDegreeLE n (fun x => c * g (x + a) - c * g x)
    rw [e]; exact hasDifferenceDegreeLE_const_mul n c (hg a)

theorem Dg_translate : ∀ (n : ℕ) (b : Fin r → ℤ) {g : (Fin r → ℤ) → ℤ}, HasDifferenceDegreeLE n g → HasDifferenceDegreeLE n (fun x => g (x + b))
  | 0, b, g, hg => fun x a => by
    show g (x + a + b) = g (x + b)
    rw [add_right_comm]; exact hg (x + b) a
  | n + 1, b, g, hg => fun a => by
    have e : (fun x => g (x + a + b) - g (x + b)) = fun x => g (x + b + a) - g (x + b) :=
      funext fun x => by rw [add_right_comm]
    show HasDifferenceDegreeLE n (fun x => g (x + a + b) - g (x + b))
    rw [e]; exact Dg_translate n b (hg a)

theorem Dg_succ_of_Dg : ∀ (n : ℕ) {g : (Fin r → ℤ) → ℤ}, HasDifferenceDegreeLE n g → HasDifferenceDegreeLE (n + 1) g
  | 0, g, hg => fun a x b => by
    show g (x + b + a) - g (x + b) = g (x + a) - g x
    rw [hg (x + b) a, hg x a, sub_self, sub_self]
  | n + 1, g, hg => fun a => Dg_succ_of_Dg n (hg a)

theorem hasDifferenceDegreeLE_mono {m n : ℕ} (hmn : m ≤ n) {g : (Fin r → ℤ) → ℤ} (hg : HasDifferenceDegreeLE m g) : HasDifferenceDegreeLE n g := by
  induction n, hmn using Nat.le_induction with
  | base => exact hg
  | succ n _ ih => exact Dg_succ_of_Dg n ih

theorem Dg_of_const (n : ℕ) (c : ℤ) : HasDifferenceDegreeLE n (fun _ : Fin r → ℤ => c) :=
  hasDifferenceDegreeLE_mono (Nat.zero_le n) (fun _ _ => rfl)

theorem eq_const_of_Dg_zero {g : (Fin r → ℤ) → ℤ} (hg : HasDifferenceDegreeLE 0 g) : g = fun _ => g 0 :=
  funext fun x => by simpa using hg 0 x

theorem hasDifferenceDegreeLE_mul : ∀ (m n : ℕ) {g h : (Fin r → ℤ) → ℤ}, HasDifferenceDegreeLE m g → HasDifferenceDegreeLE n h →
    HasDifferenceDegreeLE (m + n) (fun x => g x * h x) := by
  intro m
  induction m with
  | zero =>
    intro n g h hg hh
    rw [eq_const_of_Dg_zero hg, Nat.zero_add]
    exact hasDifferenceDegreeLE_const_mul n (g 0) hh
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro g h hg hh
      rw [eq_const_of_Dg_zero hh, Nat.add_zero]
      have e : (fun x => g x * h 0) = fun x => h 0 * g x := funext fun x => by ring
      rw [e]; exact hasDifferenceDegreeLE_const_mul _ (h 0) hg
    | succ n ihn =>
      intro g h hg hh a
      have e : (fun x => g (x + a) * h (x + a) - g x * h x) =
          fun x => (g (x + a) - g x) * h (x + a) + g x * (h (x + a) - h x) :=
        funext fun x => by ring
      show HasDifferenceDegreeLE (m + 1 + n) (fun x => g (x + a) * h (x + a) - g x * h x)
      rw [e]
      refine hasDifferenceDegreeLE_add _ ?_ (ihn hg (hh a))
      have := ihm (n + 1) (hg a) (Dg_translate (n + 1) a hh)
      rwa [show m + (n + 1) = m + 1 + n by omega] at this

theorem Dg_one_coord (i : Fin r) : HasDifferenceDegreeLE 1 (fun x : Fin r → ℤ => x i) := fun a x b => by
  show (x + b + a) i - (x + b) i = (x + a) i - x i
  simp only [Pi.add_apply]; ring

theorem Dg_coord_pow (i : Fin r) : ∀ k : ℕ, HasDifferenceDegreeLE k (fun x : Fin r → ℤ => x i ^ k)
  | 0 => by simpa using Dg_of_const (r := r) 0 1
  | k + 1 => by
    have := hasDifferenceDegreeLE_mul k 1 (Dg_coord_pow i k) (Dg_one_coord i)
    simpa [pow_succ] using this

theorem Dg_prod_coord_pow (d : Fin r → ℕ) (s : Finset (Fin r)) :
    HasDifferenceDegreeLE (∑ i ∈ s, d i) (fun x : Fin r → ℤ => ∏ i ∈ s, x i ^ d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dg_of_const (r := r) 0 1
  | insert a s ha ih =>
    have := hasDifferenceDegreeLE_mul _ _ (Dg_coord_pow a (d a)) ih
    simpa [Finset.sum_insert ha, Finset.prod_insert ha] using this

theorem Dg_finset_sum {ι : Type} (n : ℕ) (s : Finset ι) {g : ι → (Fin r → ℤ) → ℤ}
    (hg : ∀ i ∈ s, HasDifferenceDegreeLE n (g i)) : HasDifferenceDegreeLE n (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dg_of_const (r := r) n 0
  | insert a s ha ih =>
    have := hasDifferenceDegreeLE_add n (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using this

theorem Dg_two_eval_of_totalDegree_le (q : MvPolynomial (Fin r) ℤ) (hq : q.totalDegree ≤ 2) :
    HasDifferenceDegreeLE 2 (fun x => eval x q) := by
  have e : (fun x => eval x q) = fun x => ∑ d ∈ q.support, coeff d q * ∏ i, x i ^ d i :=
    _root_.funext fun x => CompatibilityTheory.MvPolynomial.eval_eq' x q
  rw [e]
  refine Dg_finset_sum 2 _ fun d hd => hasDifferenceDegreeLE_const_mul 2 _ (hasDifferenceDegreeLE_mono ?_ (Dg_prod_coord_pow (fun i => d i) Finset.univ))
  have h1 := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  omega

theorem thirdDifference_of_hasDifferenceDegreeLE_two {g : (Fin r → ℤ) → ℤ} (hg : HasDifferenceDegreeLE 2 g) : T3 g := by
  intro x a b c
  have h := hg a b x c
  simp only at h
  rw [show x + c + b + a = x + a + b + c by abel, show x + c + b = x + b + c by abel,
    show x + c + a = x + a + c by abel, show x + b + a = x + a + b by abel] at h
  simp only [d3]; linarith

theorem T3_eval (q : MvPolynomial (Fin r) ℤ) (hq : q.totalDegree ≤ 2) :
    T3 (fun x => eval x q) := thirdDifference_of_hasDifferenceDegreeLE_two (Dg_two_eval_of_totalDegree_le q hq)

end PadicSections.G.PolynomialMapDegreeDifferences
