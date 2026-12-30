import Gln.GaussianModel.FiniteCovers.InfinitePlace.Plane
import Gln.GaussianModel.FiniteCovers.Entropy.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Defs

noncomputable section
namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Entropy Filter Set Real

variable {Z : Flow} (γ : Z →ₜ* GalQ) (Fr : Nat.Primes → Z → Prop)

structure Push {s : ℕ} (m : ℕ) (a : GalQ → Fin s → ℤ_[2]) (b : Z → Fin s → ℝ) where
  adic : C(GalQ, Fin s → ℤ_[2])
  real : C(Z, Fin s → ℝ)
  w : ℕ
  w_le : w ≤ 2 * m
  weight (z t) : real (z * Z.real t) = exp (w * t / 2) • real z
  int : ∀ᶠ p in cofinite, ∀ θ, Fr p θ → ∃ k : ℤ, ∀ z, a (γ (θ * z⁻¹)) ⬝ᵥ adic (γ z) = k ∧ b (θ * z⁻¹) ⬝ᵥ real z = k
  inv : ∀ᶠ p in cofinite, ∀ θ, Fr p θ → ∃ k : ℤ, ∀ z,
    p.1 ^ m * (a (γ (z * θ)⁻¹) ⬝ᵥ adic (γ z)) = k ∧ p.1 ^ m * (b (z * θ)⁻¹ ⬝ᵥ real z) = k

structure Coords where
  (s m : ℕ)
  adic : C(GalQ, Fin s → ℤ_[2])
  real : C(Z, Fin s → ℝ)
  primitive (σ) : ∃ i, IsUnit (adic σ i)
  independent : ∃ σ : Fin s → GalQ, LinearIndependent ℤ_[2] (adic ∘ σ)
  level : ∃ C : ℝ, ∀ n : ℕ, ∃ H, Tame (C * (n + 1)) H ∧ ∀ σ, ∀ τ ∈ H, ∀ i, (adic (σ * τ) i).toZModPow n = (adic σ i).toZModPow n
  lie : ∃ (Z' : Flow) (_ : Linear Z') (q : Onto Z Z') (C : ℝ), ∀ ζ, ‖real ζ‖ ≤ C * exp (m * max (Z.pos ζ) 0) ∧
    ∀ u, dist (q u) 1 ≤ 1 → ‖real (ζ * u) - real ζ‖ ≤ C * exp (m * max (Z.pos ζ) 0) * dist (q u) 1
  adic_push (i) : ∃ (P : Push γ Fr m adic real) (σ : GalQ), P.adic σ = Pi.single i 1
  real_push (i) : ∃ (P : Push γ Fr m adic real) (z : Z), P.real z = Pi.single i 1

abbrev Point (s N : ℕ) := (Fin s → ZMod (2 ^ N)) × (Fin s → ZMod (2 ^ N))

def number {s N : ℕ} (a : Fin s → ℤ_[2]) (b : Fin s → ℝ) (v : Point s N) : ZMod (2 ^ N) :=
  ∑ i, (a i).toZModPow N * v.1 i - ⌊∑ i, b i * (v.2 i).val⌋

def lead {N : ℕ} (k : ℕ) (x : ZMod (2 ^ N)) : ℕ := x.val / 2 ^ (N - k)

namespace Coords
variable {γ Fr} (K : Coords γ Fr)

abbrev Ω (n : ℕ) := Point K.s ((4 * K.m + 1) * n)

def word (n : ℕ) (z : Z) (v : K.Ω n) : ℕ := lead ((2 * K.m + 1) * n) (number (K.adic (γ z⁻¹)) (K.real z⁻¹) v)

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C}

structure Common {n : ℕ} (M : Model G (K.Ω n)) (ε : ℝ) (leaf : ℂ → Z) (J : ℕ) (step e : ℂ) (φ : L.SubspaceFlag → ℝ) : Prop where
  zero : φ 0 = 0
  lipschitz {y y' : L.SubspaceFlag} : y.In (fun X => C X ∧ On G.sites X) → y'.In (fun X => C X ∧ On G.sites X) → φ y - φ y' ≤ 2 * √n * d2 y y'
  le_add {y y' : L.SubspaceFlag} : y.In (fun X => C X ∧ On G.sites X) → y'.In (fun X => C X ∧ On G.sites X) → φ y + φ y' ≤ φ (y + y')
  positive {α : Type} (k : K.Ω n → α) : -ε * n ≤ φ (M.flag k)
  adic : φ (M.neg Prod.snd) ≤ -n / 2
  real : φ (M.neg Prod.fst) ≤ -n / 2
  blind {α : Type} {k : K.Ω n → α} {i : ℕ} : i < J →
    (∀ s : ℂ, ‖s‖ ≤ 1 → |(s / e).re| ≤ (4 ^ n)⁻¹ → given (K.word n (leaf (i * step + s))) k ≤ √n) → -ε * n ≤ φ (M.neg k)

variable (G) in
def HasCommon (ι : ℂˣ →ₜ* Z) : Prop := ∀ (J : ℕ) (e : ℂ) (O : Set ℂ), ‖e‖ = 1 → IsOpen O → O.Nonempty →
  (∀ s ∈ O, 0 < s.re ∧ ‖s‖ < (20 * (J + 1) : ℝ)⁻¹) → ∀ ε > 0, ∀ᶠ n in atTop, ∃ (M : Model G (K.Ω n)) (φ : L.SubspaceFlag → ℝ) (z g : Z), ∃ step ∈ O,
    |Z.pos z| ≤ 1 ∧ K.Common M ε (fun s => z * (g * ι (expUnit s) * g⁻¹)) J step e φ

def HasCharacters (ι : ℂˣ →ₜ* Z) (X : Multiset (ℂ × ℂ)) : Prop := ∃ f : Z → ℝ, (∀ g z, f (g * z * g⁻¹) = f z) ∧
  Submodule.span ℝ (range fun i ζ => K.real ζ i) = .span ℝ (range fun z ζ => f (ζ * z)) ∧
    (∀ s, f (ι (expUnit s)) = (X.map fun p => Complex.exp (p.1 * s + p.2 * star s)).sum) ∧
      ∀ z, (fun s => (f (ι (expUnit s) * z) : ℂ)) ∈ Submodule.span ℂ ((fun p s => Complex.exp (p.1 * s + p.2 * star s)) '' {p | p ∈ X})

open Classical in
def FewCharacters (ι : ℂˣ →ₜ* Z) : Prop := ∀ X, K.HasCharacters ι X →
  (0 ∈ X → {p ∈ X.toFinset | p.1 = p.2}.card ≤ K.m + 1) ∧ ∀ w : ℝ, (∀ p ∈ X, p.1 + p.2 = w) → X.toFinset.card ≤ K.m + 1

end Coords
end FiniteCoverTheory.Converse
