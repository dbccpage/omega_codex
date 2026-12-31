import Mathlib

namespace PadicSections.G.ThirdDifferenceOperator

variable {r : ℕ} {A : Type} [AddCommGroup A]

def d3 (f : (Fin r → ℤ) → A) (x a b c : Fin r → ℤ) : A :=
  f (x + a + b + c) + f (x + a) + f (x + b) + f (x + c) -
    (f (x + a + b) + f (x + a + c) + f (x + b + c) + f x)

def T3 (f : (Fin r → ℤ) → A) : Prop := ∀ x a b c, d3 f x a b c = 0

def cc (n : ℤ) : ℤ := n * (n - 1) / 2

theorem two_mul_cc (n : ℤ) : 2 * cc n = n * (n - 1) := by
  unfold cc
  exact Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd

theorem cc_succ (n : ℤ) : cc (n + 1) = cc n + n := by
  have h1 := two_mul_cc (n + 1)
  have h2 := two_mul_cc n
  have : 2 * cc (n + 1) = 2 * (cc n + n) := by rw [h1, mul_add, h2]; ring
  omega

theorem cc_zero : cc 0 = 0 := by decide

def QuadraticNormalForm (a0 : A) (b c : Fin r → A) (C : Fin r → Fin r → A) (v : Fin r → ℤ) : A :=
  a0 + ∑ i, (v i • b i + cc (v i) • c i) +
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j < i), (v i * v j) • C j i

theorem T3_const (k : A) : T3 (fun _ : Fin r → ℤ => k) := by
  intro x a b c; simp only [d3]; abel

theorem T3_add {f g : (Fin r → ℤ) → A} (hf : T3 f) (hg : T3 g) : T3 (fun v => f v + g v) := by
  intro x a b c
  have h1 := hf x a b c
  have h2 := hg x a b c
  simp only [d3] at h1 h2 ⊢
  have e : ∀ p q : A, p = 0 → q = 0 → p + q = 0 := fun p q hp hq => by simp [hp, hq]
  convert e _ _ h1 h2 using 1; abel

theorem T3_sum {ι : Type} (s : Finset ι) {f : ι → (Fin r → ℤ) → A} (hf : ∀ i ∈ s, T3 (f i)) :
    T3 (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T3_const (r := r) (0 : A)
  | insert a s ha ih =>
    have h := T3_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h

theorem T3_smul {g : (Fin r → ℤ) → ℤ} (hg : T3 g) (k : A) : T3 (fun v => g v • k) := by
  intro x a b c
  have h := hg x a b c
  simp only [d3] at h ⊢
  rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← sub_smul, h,
    zero_smul]

theorem T3_coord (i : Fin r) : T3 (fun v : Fin r → ℤ => v i) := by
  intro x a b c; simp only [d3, Pi.add_apply]; ring

theorem T3_mul (i j : Fin r) : T3 (fun v : Fin r → ℤ => v i * v j) := by
  intro x a b c; simp only [d3, Pi.add_apply]; ring

theorem T3_cc (i : Fin r) : T3 (fun v : Fin r → ℤ => cc (v i)) := by
  intro x a b c
  have h : (2 : ℤ) * d3 (fun v : Fin r → ℤ => cc (v i)) x a b c = 0 := by
    simp only [d3, mul_sub, mul_add, two_mul_cc, Pi.add_apply]; ring
  simpa using h

theorem thirdDifference_quadraticNormalForm (a0 : A) (b c : Fin r → A) (C : Fin r → Fin r → A) : T3 (QuadraticNormalForm a0 b c C) := by
  unfold QuadraticNormalForm
  refine T3_add (T3_add (T3_const a0) (T3_sum _ fun i _ => T3_add (T3_smul (T3_coord i) _)
    (T3_smul (T3_cc i) _))) (T3_sum _ fun i _ => T3_sum _ fun j _ => T3_smul (T3_mul i j) _)

theorem map_quadraticNormalForm {A' : Type} [AddCommGroup A'] (χ : A →+ A') (a0 : A) (b c : Fin r → A)
    (C : Fin r → Fin r → A) (v : Fin r → ℤ) :
    χ (QuadraticNormalForm a0 b c C v) = QuadraticNormalForm (χ a0) (fun i => χ (b i)) (fun i => χ (c i)) (fun j i => χ (C j i)) v := by
  simp [QuadraticNormalForm, map_add, map_sum, map_zsmul]

end PadicSections.G.ThirdDifferenceOperator
