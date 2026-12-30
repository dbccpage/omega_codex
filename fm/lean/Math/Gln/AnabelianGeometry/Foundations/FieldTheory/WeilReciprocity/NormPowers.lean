import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.ConjugatedFactors

noncomputable section

namespace PadicSections
namespace G
namespace NormPowerSymbol

open ChebotarevFiniteFieldSplit FrobeniusOrbitProductShift FrobeniusPowerPeriod

variable {A : Type} [Field A]

theorem exp_split (q L n : ℕ) (hq : 1 ≤ q) (hL : 0 < L) (hd : L ∣ q - 1) :
    (q ^ n - 1) / L = (∑ i ∈ Finset.range n, q ^ i) * ((q - 1) / L) := by
  obtain ⟨m, hm⟩ := hd
  rw [← geom_sum_mul_of_one_le hq n, hm, Nat.mul_div_cancel_left m hL,
    mul_comm L m, ← mul_assoc, Nat.mul_div_cancel _ hL]

theorem pow_norm (q L n : ℕ) (hq : 1 ≤ q) (hL : 0 < L) (hd : L ∣ q - 1) (x : A) :
    x ^ ((q ^ n - 1) / L) = (∏ i ∈ Finset.range n, x ^ (q ^ i)) ^ ((q - 1) / L) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, exp_split q L n hq hL hd]

theorem Ph_pow_div_eq_prod_fz_pow_div (p : ℕ) [Fact p.Prime] [CharP A p] (f s d L : ℕ) (hL : 0 < L)
    (hdv : L ∣ p ^ f - 1) (w₀ : A) (w₁ : Option A) (a : A)
    (h0 : w₀ ^ ((p ^ f) ^ s) = w₀) (h1 : ∀ w ∈ w₁, w ^ ((p ^ f) ^ s) = w)
    (ha : a ^ ((p ^ f) ^ d) = a) :
    FrobeniusConjugateProduct (p ^ f) s w₀ w₁ a ^ (((p ^ f) ^ d - 1) / L) =
      (∏ i ∈ Finset.range d, fz w₀ w₁ (a ^ ((p ^ f) ^ i))) ^ (((p ^ f) ^ s - 1) / L) := by
  have hq : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [pow_norm _ L d hq hL hdv, pow_norm _ L s hq hL hdv]
  congr 1
  simp only [Ph_pow_pow_eq_prod_tt p f s w₀ w₁ a h0 h1, u_pow p f d w₀ w₁ a ha]
  exact Finset.prod_comm

end NormPowerSymbol
end G
end PadicSections
