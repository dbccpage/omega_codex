import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Defs
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.ShortIntervalPrimes

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations Cost Real Filter Set

def around (ξ r : ℝ) : Finset Nat.Primes := (finite_window ξ r).toFinset

@[simp] theorem mem_around {ξ r q} : q ∈ around ξ r ↔ q.1 % 4 = 1 ∧ |log q - ξ| < r := by simp [around]

theorem window_eq (ξ) : window ξ = around ξ (1 / 50) := rfl

theorem around_subset {ξ ξ' r r' : ℝ} (h : |ξ - ξ'| + r ≤ r') : around ξ r ⊆ around ξ' r' := fun q m =>
  mem_around.2 ((mem_around.1 m).imp id fun _ => by linarith [abs_sub_le (log q) ξ ξ'])

theorem Prime.log_div_pos (q : Nat.Primes) : 0 < log q / q := div_pos (log_pos (mod_cast q.2.one_lt)) (mod_cast q.2.pos)

theorem weight_le_weight {S S' : Finset Nat.Primes} (h : S ⊆ S') : weight S ≤ weight S' :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun q _ _ => (Prime.log_div_pos q).le

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P)
include T

theorem eventually_around : ∀ᶠ ξ in atTop, ∀ r ∈ Icc (1 / 50 : ℝ) (1 / 3), weight (around ξ r) ∈ Icc (1 / 100) 1 := by
  classical
  obtain ⟨A, h⟩ := T.sum_short
  have key (r) (m : 2 * r ∈ Ioc (0 : ℝ) (1 / 2)) (c : ℝ) : ∀ᶠ ξ in atTop, |weight (around (ξ + c) r) - r| ≤ (2 * r) ^ 2 := by
    filter_upwards [eventually_ge_atTop (A * (1 + log (2 * r)⁻¹) + r - c)] with ξ l
    obtain ⟨s, e, k⟩ := h _ m (ξ + c - r) (by linarith)
    obtain rfl : s = around (ξ + c) r := by ext q; rw [e, mem_around, abs_lt]; grind
    simpa [weight] using k
  filter_upwards [key (1 / 50) (by norm_num) 0, key (1 / 4) (by norm_num) (1 / 8), key (1 / 4) (by norm_num) (-(1 / 8))] with ξ a b c r m
  rw [abs_le] at a b c
  constructor
  · linarith [a.1, weight_le_weight (around_subset (ξ := ξ + 0) (ξ' := ξ) (r := 1 / 50) (r' := r) (by simpa using m.1))]
  · have s : around ξ r ⊆ around (ξ + 1 / 8) (1 / 4) ∪ around (ξ + -(1 / 8)) (1 / 4) := fun q => by
      simp only [Finset.mem_union, mem_around, abs_lt]; grind
    have := Finset.sum_union_inter (s₁ := around (ξ + 1 / 8) (1 / 4)) (s₂ := around (ξ + -(1 / 8)) (1 / 4)) (f := fun q => log q / q)
    have n := weight_le_weight (Finset.empty_subset (around (ξ + 1 / 8) (1 / 4) ∩ around (ξ + -(1 / 8)) (1 / 4)))
    have s := weight_le_weight s
    simp only [weight, Finset.sum_empty] at *
    linarith [b.2, c.2]

theorem eventually_weight : ∀ᶠ ξ in atTop, weight (window ξ) ∈ Icc (1 / 100) 1 := (eventually_around T).mono fun _ h => h _ (by norm_num)

theorem eventually_large : ∀ᶠ ξ in atTop, ∀ q ∈ around ξ 1, T.Large q := by
  obtain ⟨u, h⟩ := T.exists_large
  filter_upwards [eventually_ge_atTop (u + 1)] with ξ l q m
  exact h q (by linarith [(abs_lt.1 (mem_around.1 m).2).1])

end FiniteCoverTheory.Generic
