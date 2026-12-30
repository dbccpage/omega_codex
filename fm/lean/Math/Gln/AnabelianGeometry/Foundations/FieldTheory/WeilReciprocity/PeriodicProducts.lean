import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ChebotarevStepStatement

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOrbitProductShift

open ChebotarevFiniteFieldSplit

variable {A : Type} [Field A]

theorem fz_pow (p : ℕ) [Fact p.Prime] [CharP A p] (n : ℕ) (w₀ : A) (w₁ : Option A) (z : A) :
    fz w₀ w₁ z ^ (p ^ n) = fz (w₀ ^ (p ^ n)) (w₁.map fun w => w ^ (p ^ n)) (z ^ (p ^ n)) := by
  cases w₁ with
  | none => simp [fz, sub_pow_char_pow]
  | some w => simp [fz, div_pow, sub_pow_char_pow]

theorem prod_shift {M : Type} [CommMonoid M] (F : ℕ → M) (d : ℕ) (hF : ∀ n, F (n + d) = F n) :
    ∀ j, ∏ i ∈ Finset.range d, F (i + j) = ∏ i ∈ Finset.range d, F i := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    cases d with
    | zero => simp
    | succ e =>
      have h1 : ∏ i ∈ Finset.range (e + 1), F (i + (j + 1)) =
          (∏ i ∈ Finset.range e, F (i + 1 + j)) * F (e + 1 + j) := by
        rw [Finset.prod_range_succ]
        congr 1
        · exact Finset.prod_congr rfl fun i _ => by congr 1; omega
        · congr 1; omega
      have h2 : ∏ i ∈ Finset.range (e + 1), F (i + j) =
          (∏ i ∈ Finset.range e, F (i + 1 + j)) * F (0 + j) := Finset.prod_range_succ' _ _
      rw [h1, h2]
      congr 1
      have := hF j
      rw [show e + 1 + j = j + (e + 1) by omega, this, zero_add]

end FrobeniusOrbitProductShift
end G
end PadicSections
