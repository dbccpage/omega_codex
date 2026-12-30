import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RankAndEquidistribution

open Finset Filter Topology Polynomial

def E2 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (B : Matrix (Fin n) (Fin n) F) (rh : ℕ),
    (∀ i, 1 ≤ i → (B ^ i).rank = rh) →
    ∃ g : F[X], B.charpoly = X ^ (n - rh) * g ∧ g.eval 0 ≠ 0

def D4 : Prop :=
  ∀ (t L q : ℕ), 2 ≤ q → ∀ (X : ℕ → Finset (Fin t → ℝ)) (w : ℕ → (Fin t → ℝ) → ℝ),
    (∀ n y, 0 ≤ w n y) → (∀ n, ∑ y ∈ X n, w n y = 1) →
    (∀ k : Fin t → ℤ, k ≠ 0 → Tendsto (fun n => ‖∑ y ∈ X n, (w n y : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * y i : ℝ) : ℂ))‖) atTop (𝓝 0)) →
    ∀ b : Fin t → ℕ, (∀ i, b i < q ^ L) →
      Tendsto (fun n => ∑ y ∈ (X n).filter (fun y => ∀ i,
          (b i : ℝ) / (q : ℝ) ^ L ≤ Int.fract (y i) ∧ Int.fract (y i) < ((b i : ℝ) + 1) / (q : ℝ) ^ L),
        w n y) atTop (𝓝 (((q : ℝ) ^ L) ^ t)⁻¹)

def D5 : Prop :=
  ∀ la : (n : ℕ) → ZMod n,
    (∀ m n (h : m ∣ n), ZMod.castHom h (ZMod m) (la n) = la m) →
    (∀ c : ℤ, ∃ n, la n ≠ (c : ZMod n)) →
    ∀ B : ℕ, ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i → ∀ c : ℤ, |c| ≤ B → la i.factorial ≠ (c : ZMod i.factorial)

end RankAndEquidistribution
end G
end PadicSections
