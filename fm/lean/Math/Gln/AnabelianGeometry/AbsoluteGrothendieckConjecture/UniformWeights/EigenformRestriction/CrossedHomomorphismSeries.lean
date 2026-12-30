import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenformRestriction.PolynomialDifferences

namespace AbsoluteGrothendieck.UniformWeights.EigenformRestriction
open MvPolynomial AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section

variable {K : Type} [Field K] [CharZero K] {m R : ℕ} (a : Fin R → Fin m → K)
  (q : Fin R → MvPolynomial (Fin m) K)

def crossedHomSeries : ℕ → (List (Fin R) → K) → MvPolynomial (Fin m) K
  | 0, _ => 0
  | n + 1, c => ∑ r, (c [r] • q r + mvPolynomialDiff (a r) (crossedHomSeries n fun w => c (r :: w)))

theorem crossedHomSeries_add_mul (n : ℕ) (c c' : List (Fin R) → K) (t : K) :
    crossedHomSeries a q n (fun w => c w + t * c' w) = crossedHomSeries a q n c + t • crossedHomSeries a q n c' := by
  induction n generalizing c c' with
  | zero => simp [crossedHomSeries]
  | succ n ih =>
    simp only [crossedHomSeries, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ih (fun w => c (r :: w)) (fun w => c' (r :: w)), mvPolynomialDiff_add, mvPolynomialDiff_smul]
    module

theorem crossedHomSeries_eq_zero (n : ℕ) (c : List (Fin R) → K) (h : ∀ w, w ≠ [] → c w = 0) : crossedHomSeries a q n c = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [crossedHomSeries]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [h [r] (by simp), ih _ (fun w _ => h _ (by simp)), mvPolynomialDiff_zero, zero_smul, add_zero]

theorem crossedHomSeries_mem_polysKilledByDiffs {j : ℕ} (hq : ∀ r, q r ∈ polysKilledByDiffs (m := m) j) (n : ℕ) (c : List (Fin R) → K) :
    crossedHomSeries a q n c ∈ polysKilledByDiffs (m := m) j := by
  induction n generalizing c with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.add_mem _ (Submodule.smul_mem _ _ (hq r)) (mvPolynomialDiff_mem_polysKilledByDiffs (ih _) _)

theorem iteratedPolyDiff_sum (as : List (Fin m → K)) (s : Finset (Fin R)) (f : Fin R → MvPolynomial (Fin m) K) :
    iteratedPolyDiff as (∑ r ∈ s, f r) = ∑ r ∈ s, iteratedPolyDiff as (f r) := by
  induction s using Finset.induction_on with
  | empty => simpa using iteratedPolyDiff_zero as
  | insert r s hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, iteratedPolyDiff_add, ih]

theorem crossedHomSeries_stable {j : ℕ} (hq : ∀ r, q r ∈ polysKilledByDiffs (m := m) j) (n : ℕ) (c : List (Fin R) → K)
    (as : List (Fin m → K)) (h : j ≤ as.length + n) :
    iteratedPolyDiff as (crossedHomSeries a q (n + 1) c) = iteratedPolyDiff as (crossedHomSeries a q n c) := by
  induction n generalizing c as with
  | zero =>
    rw [G_long (crossedHomSeries_mem_polysKilledByDiffs a q hq _ c) as h, G_long (crossedHomSeries_mem_polysKilledByDiffs a q hq _ c) as h]
  | succ n ih =>
    rw [crossedHomSeries, iteratedPolyDiff_sum]
    conv_rhs => rw [crossedHomSeries, iteratedPolyDiff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [iteratedPolyDiff_add, iteratedPolyDiff_add, ← iteratedPolyDiff_cons, ← iteratedPolyDiff_cons, ih _ (a r :: as) (by simp; omega)]

def letterMulSeries (r : Fin R) (c : List (Fin R) → K) : List (Fin R) → K
  | [] => 0
  | s :: w => if s = r then c w else 0

theorem crossedHomSeries_letterMulSeries (n : ℕ) (r : Fin R) (c : List (Fin R) → K) :
    crossedHomSeries a q (n + 1) (letterMulSeries r c) = c [] • q r + mvPolynomialDiff (a r) (crossedHomSeries a q n c) := by
  rw [crossedHomSeries, Finset.sum_eq_single r]
  · simp [letterMulSeries]
  · intro s _ hs
    rw [crossedHomSeries_eq_zero a q n _ (fun w _ => by simp [letterMulSeries, hs]), mvPolynomialDiff_zero]
    simp [letterMulSeries, hs]
  · simp

theorem crossedHomSeries_generator {j : ℕ} (hq : ∀ r, q r ∈ polysKilledByDiffs (m := m) j) (r : Fin R) (c : List (Fin R) → K)
    (h1 : c [] = 1) (x : Fin m → K) :
    eval x (crossedHomSeries a q (j + 1) fun w => c w + 1 * letterMulSeries r c w) =
      eval x (q r) + eval (x + a r) (crossedHomSeries a q (j + 1) c) := by
  have h := crossedHomSeries_stable a q hq j c [a r] (by simp)
  change mvPolynomialDiff (a r) _ = mvPolynomialDiff (a r) _ at h
  rw [crossedHomSeries_add_mul, crossedHomSeries_letterMulSeries, ← h, h1, one_smul, one_smul, map_add, map_add, eval_D]
  ring

theorem continuous_eval_crossedHomSeries [TopologicalSpace K] [IsTopologicalRing K] {Y : Type} [TopologicalSpace Y] (n : ℕ)
    (c : Y → List (Fin R) → K) (hc : ∀ w, Continuous fun y => c y w) (x : Fin m → K) :
    Continuous fun y => eval x (crossedHomSeries a q n (c y)) := by
  induction n generalizing c x with
  | zero => simpa [crossedHomSeries] using continuous_const
  | succ n ih =>
    simp only [crossedHomSeries, map_sum, map_add, eval_D, smul_eval]
    refine continuous_finset_sum _ fun r _ => ((hc _).mul continuous_const).add ?_
    exact (ih (fun y w => c y (r :: w)) (fun w => hc _) _).sub (ih (fun y w => c y (r :: w)) (fun w => hc _) _)

end
end AbsoluteGrothendieck.UniformWeights.EigenformRestriction
