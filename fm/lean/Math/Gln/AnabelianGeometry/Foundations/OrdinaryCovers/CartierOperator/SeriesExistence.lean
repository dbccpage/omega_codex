import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.SeriesAndLogarithmicForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem sum_range_mul_eq_sum_sum_fin {R : Type u} [AddCommMonoid R] (q n : ℕ) (f : ℕ → R) :
    ∑ i ∈ Finset.range (q * n), f i = ∑ s ∈ Finset.range n, ∑ j : Fin q, f (q * s + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun j => f (q * n + j))]

theorem cartierExpansionExistsImplication_holds (q : ℕ) : CartierExpansionExistsImplication.{u} q := by
  intro hFrob hDisc hMin hChar k F _ _ _ _ _ hq hFF C hC V t ht ω a ha
  have : CharP F q := charP_of_charP_constants (k := k) q
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨h, rfl, hser⟩ := ha
  obtain ⟨g, rfl⟩ := hFrob k F hq hFF V t ht h
  have hq1 : q - 1 < q := Nat.sub_lt hq.pos one_pos
  choose β hβ using fun i : ℕ => IsAlgClosed.exists_pow_nat_eq (a i) hq.pos
  refine ⟨fun s => β (q * (s + 1) - 1),
    ⟨g ⟨q - 1, hq1⟩, hChar k F hq hFF C hC t g ⟨q - 1, hq1⟩ rfl, ?_⟩, fun i => hβ _⟩
  intro n
  dsimp only
  let P : Fin q → F := fun j => ∑ s ∈ Finset.range n, algebraMap k F (β (q * s + j)) * t ^ s
  have key : ∑ i ∈ Finset.range (q * n), algebraMap k F (a i) * t ^ i =
      ∑ j : Fin q, P j ^ q * t ^ (j : ℕ) := by
    rw [sum_range_mul_eq_sum_sum_fin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P]
    rw [sum_pow_char, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow, ← map_pow, hβ, ← pow_mul, mul_assoc, ← pow_add, mul_comm s q]
  have hdiff : (∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) -
      ∑ i ∈ Finset.range (q * n), algebraMap k F (a i) * t ^ i =
      ∑ j : Fin q, (g - P) j ^ q * t ^ (j : ℕ) := by
    rw [key, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.sub_apply, sub_pow_char, sub_mul]
  have hv := hser (q * n)
  rw [hdiff, ← zpow_natCast] at hv
  have hm := hMin k F hq hFF V t ht (g - P) ((q * n : ℕ) : ℤ) hv ⟨q - 1, hq1⟩
  have hfin := valuation_le_zpow_of_pow_mul_le (hDisc k F hq hFF) V ht hq.one_le _ _ (n : ℤ) (by push_cast; rfl) hm
  rw [zpow_natCast] at hfin
  have hPq : P ⟨q - 1, hq1⟩ = ∑ s ∈ Finset.range n, algebraMap k F (β (q * (s + 1) - 1)) * t ^ s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hidx : q * (s + 1) - 1 = q * s + (q - 1) := by
      rw [Nat.mul_succ, Nat.add_sub_assoc hq.one_le]
    rw [hidx]
  rw [← hPq]
  exact hfin

end Z
end PadicSections
