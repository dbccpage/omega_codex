import Gln.ForMathlib.LinearAlgebra.Determinant.Cramer
import Gln.ForMathlib.Height.Combination

open Real NumberField

theorem Real.log_factorial_le_sq (n : ℕ) : log n.factorial ≤ n ^ 2 :=
  calc log n.factorial ≤ log ((n : ℝ) ^ n) :=
        log_le_log (by positivity) (mod_cast n.factorial_le_pow)
    _ = n * log n := log_pow n n
    _ ≤ n ^ 2 := by grw [log_le_self n.cast_nonneg, sq]

namespace NumberField

open Matrix

variable {F ι : Type*} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

theorem Place.abs_det_le_exp (w : Place F) {A : Matrix ι ι F} {a b : ι → ℝ}
    (hA : ∀ i j, w.abs (A i j) ≤ exp (a i + b j)) :
    w.abs A.det ≤ exp (∑ i, a i + ∑ j, b j + w.arch * Fintype.card ι ^ 2) := by
  have term_le (σ : Equiv.Perm ι) :
      w.abs (σ.sign • ∏ i, A (σ i) i) ≤ exp (∑ i, a i + ∑ j, b j) := by
    simpa only [exp_add, exp_sum] using
      apply_sign_smul_prod_le w.abs.map_one.le (by simpa only [exp_add] using hA) σ
  calc w.abs A.det ≤ (Fintype.card ι).factorial ^ w.arch * exp (∑ i, a i + ∑ j, b j) := by
        simpa [det_apply, Fintype.card_perm] using
          w.abs_sum_le_card_pow_arch_mul (s := .univ) (exp_nonneg _) fun σ _ ↦ term_le σ
    _ ≤ _ := by
        grw [w.pow_arch_le_exp (by positivity) (le_exp_of_log_le (log_factorial_le_sq _)),
          ← exp_add, add_comm]

end NumberField

namespace Matrix

variable {K σ l m n : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite σ]

theorem absLogHeight_det_le [Fintype m] [DecidableEq m] [Finite n] {M : σ → Matrix m m K}
    {x : m → n → K} (hM : ∀ s i j, M s i j = 0 ∨ ∃ l, M s i j = x i l) :
    absLogHeight (fun s ↦ (M s).det) ≤
      ∑ i, absLogHeight (x i) + log (Fintype.card m).factorial := by
  let sign (p : σ × Equiv.Perm m) : K := (p.2.sign : ℤ)
  let entry (i : m) (p : σ × Equiv.Perm m) : K := M p.1 i (p.2 i)
  let term (p : σ × Equiv.Perm m) : K := sign p * ∏ i, entry i p
  have sign_sq (p) : sign p ^ 2 = 1 := by simp [sign, ← Int.cast_pow, ← Units.val_pow_eq_pow_val]
  have leibniz (s) : (M s).det = ∑ τ, term (s, τ) := (det_transpose _).symm.trans (det_apply' _)
  have terms_le : absLogHeight term ≤ ∑ i, absLogHeight (x i) :=
    calc absLogHeight term = absLogHeight fun p ↦ ∏ i, entry i p :=
          absLogHeight_mul_of_pow_eq_one _ two_ne_zero sign_sq
      _ ≤ ∑ i, absLogHeight (entry i) := absLogHeight_prod_le_sum _ _
      _ ≤ ∑ i, absLogHeight (x i) :=
          Finset.sum_le_sum fun i _ ↦ absLogHeight_le_of_range_subset fun p ↦ hM p.1 i (p.2 i)
  calc absLogHeight (fun s ↦ (M s).det) ≤ absLogHeight term + log (Fintype.card m).factorial := by
        simpa only [leibniz, Fintype.card_perm] using absLogHeight_sum_le term
    _ ≤ _ := by grw [terms_le]

theorem absLogHeight₁_det_le [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    absLogHeight₁ A.det ≤ ∑ i, affineLogHeight (A i) + log (Fintype.card n).factorial :=
  calc _ = absLogHeight fun k ↦ (![A, 1] k).det :=
        (absLogHeight₁_eq_absLogHeight _).trans
          (congrArg _ (by simp [funext_iff, Fin.forall_fin_two]))
    _ ≤ _ := absLogHeight_det_le fun
      | 0, _, j => .inr ⟨some j, rfl⟩
      | 1, i, j => by simp [Option.exists, Matrix.one_apply, ← or_assoc, em']

variable [Fintype n] {A : Matrix m n K} {r : ℕ}

theorem exists_ne_zero_mulVec_eq_zero_absLogHeight_le {H : ℝ} (hH : 0 ≤ H)
    (hA : ∀ i, absLogHeight (A i) ≤ H) (hr : Fintype.card n ≤ r)
    (hker : ∃ x : n → K, x ≠ 0 ∧ A *ᵥ x = 0) :
    ∃ x : n → K, x ≠ 0 ∧ A *ᵥ x = 0 ∧ absLogHeight x ≤ r * H + log r.factorial := by
  classical
  obtain ⟨p, det_ne, solution⟩ := A.exists_mulVec_adjugate_eq_zero
  let G := A.completion p
  let v := G.adjugate.col
  obtain ⟨j, unit, ne⟩ : ∃ j, (p j).isRight ∧ v j ≠ 0 := by
    obtain ⟨y, y_ne, hy⟩ := hker
    have spans : G.det • y = ∑ j with (p j).isRight, (G *ᵥ y) j • v j := A.det_completion_smul p hy
    by_contra! zero
    exact smul_ne_zero det_ne y_ne (spans.trans (Finset.sum_eq_zero (by simp +contextual [zero])))
  refine ⟨v j, ne, solution j unit, ?_⟩
  let M (l) := A.completion (Function.update p j (.inr l))
  have entry (l) : v j l = (M l).det := by simpa using! A.fromRows_mul_adjugate_apply p (.inr l) j
  let x (i) : n → K := (p i).elim (A ·) 1
  have x_le (i) : absLogHeight (x i) ≤ H := by
    rcases eq : p i with row | _
    · simpa [x, eq] using hA row
    · simpa [x, eq, Pi.one_def] using hH
  have rows (l i k) : M l i k = 0 ∨ M l i k = x i k := by
    obtain rfl | other := eq_or_ne i j
    · obtain ⟨_, eq⟩ := Sum.isRight_iff.1 unit
      simp [M, x, completion, eq, Matrix.one_apply, em']
    · cases eq : p i <;> simp [M, x, completion, other, eq, Matrix.one_apply, em']
  calc absLogHeight (v j) = absLogHeight fun l ↦ (M l).det := congrArg _ (funext entry)
    _ ≤ ∑ i, absLogHeight (x i) + log (Fintype.card n).factorial :=
        absLogHeight_det_le fun l i k ↦ (rows l i k).imp_right (⟨k, ·⟩)
    _ ≤ r * H + log r.factorial := by
      grw [x_le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hr]

end Matrix
