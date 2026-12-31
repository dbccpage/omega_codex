import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Statement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem exists_root_pow_eq_self_of_coeff_fixed {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (d D : ℕ) (g : Polynomial K) (hg : g ≠ 0) (hD : g.natDegree ≤ D)
    (hc : ∀ i, (g.coeff i) ^ (p ^ d) = g.coeff i) (z : K) (hz : g.eval z = 0) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ z ^ (p ^ (d * j)) = z := by
  classical
  have hmap : g.map (iterateFrobenius K p d) = g := by
    ext i; simp [Polynomial.coeff_map, iterateFrobenius_def, hc]
  have hstep : ∀ x : K, g.eval (x ^ (p ^ d)) = (g.eval x) ^ (p ^ d) := by
    intro x
    have := Polynomial.eval₂_hom (p := g) (iterateFrobenius K p d) x
    rw [← Polynomial.eval_map, hmap] at this
    simpa [iterateFrobenius_def] using this
  have hroot : ∀ i : ℕ, g.eval (z ^ (p ^ (d * i))) = 0 := by
    intro i
    induction i with
    | zero => simpa using hz
    | succ i ih =>
      have e : z ^ (p ^ (d * (i+1))) = (z ^ (p ^ (d * i))) ^ (p ^ d) := by
        rw [← pow_mul, ← pow_add, mul_add, mul_one]
      rw [e, hstep, ih, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hmaps : ∀ i ∈ Finset.range (D+1), (fun i => z ^ (p ^ (d * i))) i ∈ g.roots.toFinset := by
    intro i _
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hg).mpr (hroot i)
  have hcard : g.roots.toFinset.card < (Finset.range (D+1)).card := by
    simp only [Finset.card_range]
    have := Multiset.toFinset_card_le g.roots
    have := Polynomial.card_roots' g
    omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_range] at hi hj
  have key : ∀ a b : ℕ, a < b → b ≤ D → z ^ (p ^ (d * a)) = z ^ (p ^ (d * b)) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ z ^ (p ^ (d * j)) = z := by
    intro a b hab hb h
    refine ⟨b - a, by omega, by omega, ?_⟩
    have e : z ^ (p ^ (d * b)) = (z ^ (p ^ (d * (b - a)))) ^ (p ^ (d * a)) := by
      rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hab.le]
    rw [e] at h
    have := iterateFrobenius_inj K p (d * a) (a₁ := z) (a₂ := z ^ (p ^ (d * (b - a))))
      (by simpa [iterateFrobenius_def] using h)
    exact this.symm
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) heq
  · exact key j i h (by omega) heq.symm

end KummerReductionSourceData
end G
end PadicSections
