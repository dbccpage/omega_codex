import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ShapiroLemma

variable {X V : Type} [AddCommGroup V]

def dH {n : ℕ} (Φ : (Fin (n + 1) → X) → V) : (Fin (n + 2) → X) → V :=
  fun x => ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • Φ (x ∘ j.succAbove)

def pr (S : X → X) {m : ℕ} (x : Fin (m + 1) → X) (j : Fin (m + 1)) : Fin (m + 2) → X :=
  fun k => if h : (k : ℕ) ≤ j then S (x ⟨k, by omega⟩) else x ⟨(k : ℕ) - 1, by omega⟩

def hP (S : X → X) {m : ℕ} (Φ : (Fin (m + 2) → X) → V) : (Fin (m + 1) → X) → V :=
  fun x => ∑ j : Fin (m + 1), ((-1 : ℤ) ^ (j : ℕ)) • Φ (pr S x j)

lemma prism_zero₃ (S : X → X) {m : ℕ} (x : Fin (m + 1) → X) : pr S x 0 = Fin.cons (S (x 0)) x := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [pr]
  · simp [pr]

lemma prism_succ (S : X → X) {m : ℕ} (x : Fin (m + 2) → X) (j : Fin (m + 1)) :
    pr S x j.succ = Fin.cons (S (x 0)) (pr S (Fin.tail x) j) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [pr]
  · simp only [pr, Fin.val_succ, Fin.cons_succ, Fin.tail]
    by_cases h : (k : ℕ) ≤ j
    · rw [dif_pos (by omega), dif_pos h]; rfl
    · rw [dif_neg (by omega), dif_neg h]
      congr 1; ext; simp; omega

lemma hP_rec (S : X → X) {n : ℕ} (Φ : (Fin (n + 3) → X) → V) (x : Fin (n + 2) → X) :
    hP S Φ x = Φ (Fin.cons (S (x 0)) x) - hP S (fun z => Φ (Fin.cons (S (x 0)) z)) (Fin.tail x) := by
  unfold hP
  rw [Fin.sum_univ_succ, prism_zero₃]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg, prism_succ]

lemma dH_eq_tail_sub_dH_cons {n : ℕ} (Φ : (Fin (n + 2) → X) → V) (x : Fin (n + 3) → X) :
    dH Φ x = Φ (Fin.tail x) - dH (fun z => Φ (Fin.cons (x 0) z)) (Fin.tail x) := by
  unfold dH
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  have h1 : x ∘ Fin.succAbove 0 = Fin.tail x := by funext k; simp [Fin.tail]
  have h2 : ∀ j : Fin (n + 2), x ∘ j.succ.succAbove = Fin.cons (x 0) (Fin.tail x ∘ j.succAbove) := by
    intro j; funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp [Fin.succ_succAbove_succ, Fin.tail]
  simp only [h1, h2]

lemma homotopy_zero (S : X → X) (Φ : (Fin 1 → X) → V) (x : Fin 1 → X) :
    hP S (dH Φ) x = Φ x - Φ (S ∘ x) := by
  unfold hP dH
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, prism_zero₃]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zero_add, pow_one, neg_smul, sub_eq_add_neg]
  congr 2
  all_goals (congr 1; funext k; simp [Fin.fin_one_eq_zero k])

lemma dH_fun_sub {n : ℕ} (f g : (Fin (n + 1) → X) → V) (x : Fin (n + 2) → X) :
    dH (fun z => f z - g z) x = dH f x - dH g x := by
  simp only [dH, smul_sub, Finset.sum_sub_distrib]

lemma hP_sub (S : X → X) {m : ℕ} (f g : (Fin (m + 2) → X) → V) (x : Fin (m + 1) → X) :
    hP S (fun z => f z - g z) x = hP S f x - hP S g x := by
  simp only [hP, smul_sub, Finset.sum_sub_distrib]

lemma homogeneousDifferential_fin_one (Ψ : (Fin 1 → X) → V) (x : Fin 2 → X) :
    dH Ψ x = Ψ (Fin.tail x) - Ψ (fun _ => x 0) := by
  unfold dH
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zero_add, pow_one, neg_smul, sub_eq_add_neg]
  congr 2
  all_goals (congr 1; funext k; simp [Fin.fin_one_eq_zero k])

lemma hP_one (S : X → X) (Φ : (Fin 2 → X) → V) (z : Fin 1 → X) :
    hP S Φ z = Φ (Fin.cons (S (z 0)) z) := by
  unfold hP
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, prism_zero₃]
  simp

lemma cons_S_tail (S : X → X) {n : ℕ} (x : Fin (n + 1) → X) :
    (Fin.cons (S (x 0)) (S ∘ Fin.tail x) : Fin (n + 1) → X) = S ∘ x := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp [Fin.tail]

theorem prism (S : X → X) (n : ℕ) (Φ : (Fin (n + 2) → X) → V) (x : Fin (n + 2) → X) :
    dH (hP S Φ) x + hP S (dH Φ) x = Φ x - Φ (S ∘ x) := by
  induction n with
  | zero =>
    rw [homogeneousDifferential_fin_one, hP_one, hP_one, hP_rec]
    have e1 : (fun z : Fin 2 → X => dH Φ (Fin.cons (S (x 0)) z)) =
        fun z => Φ z - dH (fun w => Φ (Fin.cons (S (x 0)) w)) z := by
      funext z; rw [dH_eq_tail_sub_dH_cons]; simp
    rw [e1, hP_sub, homotopy_zero, dH_eq_tail_sub_dH_cons, homogeneousDifferential_fin_one]
    simp only [Fin.cons_zero, Fin.tail_cons]
    rw [← cons_S_tail S x, hP_one]
    simp only [Fin.tail]
    abel
  | succ n ih =>
    rw [hP_rec S (dH Φ) x, dH_eq_tail_sub_dH_cons (hP S Φ) x]
    have e1 : (fun z : Fin (n + 1) → X => hP S Φ (Fin.cons (x 0) z)) =
        fun z => Φ (Fin.cons (S (x 0)) (Fin.cons (x 0) z)) - hP S (fun w => Φ (Fin.cons (S (x 0)) w)) z := by
      funext z; rw [hP_rec]; simp
    have e2 : (fun z : Fin (n + 3) → X => dH Φ (Fin.cons (S (x 0)) z)) =
        fun z => Φ z - dH (fun w => Φ (Fin.cons (S (x 0)) w)) z := by
      funext z; rw [dH_eq_tail_sub_dH_cons]; simp
    rw [e1, e2, dH_fun_sub, hP_sub]
    have h3 := ih (fun w => Φ (Fin.cons (S (x 0)) w)) (Fin.tail x)
    have h4 := dH_eq_tail_sub_dH_cons (fun w => Φ (Fin.cons (S (x 0)) w)) x
    simp only [cons_S_tail] at h3
    rw [dH_eq_tail_sub_dH_cons Φ (Fin.cons (S (x 0)) x)]
    simp only [Fin.tail_cons, Fin.cons_zero]
    rw [h4, eq_sub_of_add_eq h3]
    abel

end ArtinGaloisProofs.ShapiroLemma
