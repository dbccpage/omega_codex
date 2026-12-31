import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

variable {κ : Type} [Fintype κ] {c : κ → κ → κ → ℂ} {T T' : κ → ℕ → ℂ}

theorem quadraticRecurrence_iteratedDeriv_of_ode {w : κ → ℂ → ℂ} (an : ∀ i, AnalyticAt ℂ (w i) 0)
    (h : ∀ i, ∀ᶠ s in nhds (0 : ℂ), deriv (w i) s = ∑ p, ∑ q, c i p q * (w p s * w q s)) :
    IsRec c fun i j => iteratedDeriv j (w i) 0 := by
  intro i j
  have hw : ∀ p, ContDiffAt ℂ (j : ℕ) (w p) 0 := fun p => (an p).contDiffAt
  have he := (Filter.EventuallyEq.iteratedDeriv
    (f₂ := fun s => ∑ p, ∑ q, c i p q * (w p s * w q s)) (h i) j).eq_of_nhds
  simp only at he ⊢
  rw [iteratedDeriv_succ', he, iteratedDeriv_fun_sum (fun p _ =>
    ContDiffAt.sum fun q _ => contDiffAt_const.mul ((hw p).mul (hw q)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [iteratedDeriv_fun_sum (fun q _ => contDiffAt_const.mul ((hw p).mul (hw q)))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (hw p) (hw q)]

theorem IsRec.map (h : IsRec c T) (h' : IsRec c T') (σ : ℂ →+* ℂ) (hc : ∀ i p q, σ (c i p q) = c i p q)
    (h0 : ∀ i, σ (T i 0) = T' i 0) (i j) : σ (T i j) = T' i j := by
  induction j using Nat.strong_induction_on generalizing i with
  | _ j ih =>
    cases j with
    | zero => exact h0 i
    | succ j =>
      rw [h i j, h' i j]
      simp only [map_sum, map_mul, map_natCast, hc]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [ih k (by omega), ih (j - k) (by omega)]

theorem IsRec.sm (h : IsRec c T) {a b : ℂ} {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hc : ∀ i p q, IsSmallAlgebraicInteger A (a * c i p q)) (h0 : ∀ i, IsSmallAlgebraicInteger B (b * T i 0)) (i j) :
    IsSmallAlgebraicInteger (j.factorial * ((Fintype.card κ : ℝ) ^ 2 * A) ^ j * B ^ (j + 1))
      (a ^ j * b ^ (j + 1) * T i j) := by
  induction j using Nat.strong_induction_on generalizing i with
  | _ j ih =>
    cases j with
    | zero => simpa using h0 i
    | succ j =>
      have hT : a ^ (j + 1) * b ^ (j + 1 + 1) * T i (j + 1) = ∑ p, ∑ q, a * c i p q *
          ∑ k ∈ Finset.range (j + 1), (j.choose k : ℂ) * (a ^ k * b ^ (k + 1) * T p k) *
            (a ^ (j - k) * b ^ (j - k + 1) * T q (j - k)) := by
        rw [h i j]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have ha : a ^ (j + 1) = a * (a ^ k * a ^ (j - k)) := by
          rw [← pow_add, Nat.add_sub_of_le hkj, pow_succ']
        have hb : b ^ (j + 1 + 1) = b ^ (k + 1) * b ^ (j - k + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [ha, hb]; ring
      rw [hT]
      have hS := IsSmallAlgebraicInteger.sum Finset.univ (fun p _ => IsSmallAlgebraicInteger.sum Finset.univ (fun q _ =>
        IsSmallAlgebraicInteger.mul (hc i p q) (IsSmallAlgebraicInteger.sum (Finset.range (j + 1)) (fun k hk =>
          IsSmallAlgebraicInteger.mul (IsSmallAlgebraicInteger.mul (isSmallAlgebraicInteger_natCast (j.choose k)) (ih k (Finset.mem_range.mp hk) p))
            (ih (j - k) (by omega) q)))))
      refine IsSmallAlgebraicInteger.mono hS (le_of_eq ?_)
      have hk : ∀ k ∈ Finset.range (j + 1),
          ((j.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * ((Fintype.card κ : ℝ) ^ 2 * A) ^ k *
            B ^ (k + 1)) * (((j - k).factorial : ℝ) * ((Fintype.card κ : ℝ) ^ 2 * A) ^ (j - k) *
            B ^ (j - k + 1)) = (j.factorial : ℝ) * ((Fintype.card κ : ℝ) ^ 2 * A) ^ j *
            B ^ (j + 2) := by
        intro k hk
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : ((j.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((j - k).factorial : ℝ) =
            (j.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
        have h2 : ((Fintype.card κ : ℝ) ^ 2 * A) ^ k * ((Fintype.card κ : ℝ) ^ 2 * A) ^ (j - k) =
            ((Fintype.card κ : ℝ) ^ 2 * A) ^ j := by
          rw [← pow_add, Nat.add_sub_of_le hkj]
        have h3 : B ^ (k + 1) * B ^ (j - k + 1) = B ^ (j + 2) := by
          rw [← pow_add]; congr 1; omega
        calc _ = (((j.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((j - k).factorial : ℝ)) *
              (((Fintype.card κ : ℝ) ^ 2 * A) ^ k * ((Fintype.card κ : ℝ) ^ 2 * A) ^ (j - k)) *
              (B ^ (k + 1) * B ^ (j - k + 1)) := by ring
          _ = _ := by rw [h1, h2, h3]
      rw [Finset.sum_congr rfl hk]
      simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
      rw [Nat.factorial_succ]
      push_cast
      ring

end MumfordTateTateForms
