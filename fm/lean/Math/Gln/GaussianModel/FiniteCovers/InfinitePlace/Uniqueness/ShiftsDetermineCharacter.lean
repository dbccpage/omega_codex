import Gln.GaussianModel.FiniteCovers.InfinitePlace.Defs

noncomputable section
namespace FiniteCoverTheory.HasShifts
open Complex QuaternionForms QuaternionForms.WeilReal
variable {χ χ' : WeilReal → ℂ} {μ : Multiset ℂ}

theorem re_nonneg (h : HasShifts χ μ) : ∀ m ∈ μ, 0 ≤ m.re := by
  induction h with
  | induced β => simpa using ⟨by positivity, by positivity⟩
  | add _ _ a b => exact fun m k => (Multiset.mem_add.1 k).elim (a m) (b m)
  | _ => simp

theorem factorOf (h : HasShifts χ μ) : FactorOf Basic χ fun s => (μ.map fun m => Gammaℝ (s + m)).prod := by
  induction h with
  | one β => simpa [sub_eq_add_neg] using FactorOf.basic (Basic.one β)
  | sign β => simpa only [Multiset.map_singleton, Multiset.prod_singleton, add_sub_assoc] using FactorOf.basic (Basic.sign β)
  | induced β l =>
    convert FactorOf.basic (Basic.induced β l) using 2
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, ← Gammaℝ_mul_Gammaℝ_add_one]
    ring_nf
  | zero => exact .zero
  | add _ _ a b => simp only [Multiset.map_add, Multiset.prod_add]; exact a.add b

theorem shift (h : HasShifts χ μ) (β : ℝ) : HasShifts (fun w => exp (β * pos w * I) * χ w) (μ.map (· - β * I)) := by
  have e (γ : ℝ) (w) : exp (β * pos w * I) * exp (γ * pos w * I) = exp ((γ + β : ℝ) * pos w * I) := by rw [← exp_add]; push_cast; ring_nf
  induction h with
  | one γ => simp only [e]; convert one (γ + β) using 1; simp; ring
  | sign γ => simp only [← mul_assoc, e]; convert sign (γ + β) using 1; simp [add_mul, sub_sub]
  | induced γ l => simp only [← mul_assoc _ (exp _), e]; convert induced (γ + β) l using 1; simp [add_mul, sub_sub]
  | zero => simpa using! zero
  | add _ _ a b => simp only [Multiset.map_add, Pi.add_apply, mul_add]; exact a.add b

def share (w : WeilReal) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => if phase w = 0 then -1 else 1
  | n + 3 => 2 * (phase w ^ (n + 1)).re - share w (n + 1)

theorem eq_sum (h : HasShifts χ μ) (w) : χ w = (μ.map fun m => exp (-m.im * pos w * I) * share w ⌊2 * m.re⌋₊).sum := by
  induction h with
  | @induced β n l =>
    have a : ⌊2 * (n / 2 : ℝ)⌋₊ = n := by simp [mul_div_cancel₀]
    have b : ⌊2 * (n / 2 + 1 : ℝ)⌋₊ = n + 2 := .trans (congrArg _ (by push_cast; ring)) (Nat.floor_natCast (R := ℝ) _)
    have c : share w (n + 2) = 2 * (phase w ^ n).re - share w n := by obtain _ | n := n; exacts [absurd l (by simp), by rw [share]]
    simp [a, b, c, ← mul_add]
  | add _ _ a b => simp [a, b]
  | _ => simp [share]

end FiniteCoverTheory.HasShifts
