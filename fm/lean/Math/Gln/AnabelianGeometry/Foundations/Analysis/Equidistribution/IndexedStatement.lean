import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RankAndEquidistribution

open Finset Filter Topology

def D4i : Prop :=
  ∀ (t L q : ℕ), 2 ≤ q → ∀ (Om : ℕ → Type) [∀ n, Fintype (Om n)] (w : ∀ n, Om n → ℝ)
    (y : ∀ n, Om n → Fin t → ℝ),
    (∀ n o, 0 ≤ w n o) → (∀ n, ∑ o, w n o = 1) →
    (∀ k : Fin t → ℤ, k ≠ 0 → Tendsto (fun n => ‖∑ o, (w n o : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * y n o i : ℝ) : ℂ))‖) atTop (𝓝 0)) →
    ∀ b : Fin t → ℕ, (∀ i, b i < q ^ L) →
      Tendsto (fun n => ∑ o ∈ Finset.univ.filter (fun o => ∀ i,
          (b i : ℝ) / (q : ℝ) ^ L ≤ Int.fract (y n o i) ∧ Int.fract (y n o i) < ((b i : ℝ) + 1) / (q : ℝ) ^ L),
        w n o) atTop (𝓝 (((q : ℝ) ^ L) ^ t)⁻¹)

def D5p : Prop :=
  ∀ la : (n : ℕ) → ZMod n,
    (∀ m n (h : m ∣ n), 1 ≤ m → 1 ≤ n → ZMod.castHom h (ZMod m) (la n) = la m) →
    (∀ c : ℤ, ∃ n, 1 ≤ n ∧ la n ≠ (c : ZMod n)) →
    ∀ B : ℕ, ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i → ∀ c : ℤ, |c| ≤ B → la i.factorial ≠ (c : ZMod i.factorial)

end RankAndEquidistribution
end G
end PadicSections
