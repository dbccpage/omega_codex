import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.BaseFunctions
import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.NormBound
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.DivisorPolynomial
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CompactSupportLimits

namespace FormsAsCovers.Infinity.True

open Tests Filter Topology FormsAsCovers.Infinity.Norm Near.Arch
open Grand.Limit (Divisors IsConvex)
open Capelli (Mat)

noncomputable section

variable {P Q ι : Type} {Y : Space P} {n : ℕ} {F : Setup Y}

def pull (S : Set P) (φ : P → Q) (u : Q → ℝ) : P → ℝ := S.indicator (u ∘ φ)

def Pulls [Divisors P] [Divisors Q] (S : Set P) (φ : P → Q) : Prop := ∀ u : Q → ℝ, IsConvex u → IsConvex (pull S φ u)

structure IsSlender (At : P → Point n → Prop) (z τ V W : P → ℝ) (y₀ η : ℝ) : Prop where
  le : V ≤ W
  depth : W ≤ τ
  wide : ∃ C : ℝ, ∀ p x, At p x → detAt x ≠ 0 → ‖yAt x‖ < y₀ → 0 < W p →
    |Real.log ‖detAt x‖| ≤ 1 ∧ ‖yAt x‖ ≤ y₀ / 2 * Real.exp (-4 * (W p / z p)) ∧ Real.exp (-C * (τ p / z p + 1)) ≤ ‖yAt x‖
  near : ∃ C : ℝ, ∀ p x, At p x → detAt x ≠ 0 → ‖yAt x‖ < y₀ → 0 < V p → |Real.log ‖detAt x‖| ≤ η ∧ Real.exp (-4 * (W p / z p) - C) ≤ ‖yAt x‖

def IsNarrow {F : Fibre Y} (A : Norm.Atlas n F) (Z : P → ℝ) : Prop :=
  ∀ x ∈ A.Ω, |Real.log ‖detAt x‖| ≤ 1 → ∀ t > (0 : ℝ), ‖yAt x‖ = t ^ 8 → ∀ β ∈ ({reDet, imDet} : Set (Fn n)), ∀ ε > 0,
    F.Over A.At x ε fun p y => t ^ 14 * Z p - F.z p * (β.1 y - β.1 x) ^ 2

def thomForm (x : Point n) : ExteriorFockSpace (Idx n) := (2⁻¹ : ℂ) ^ (n - 1) • Thom.polyForm x

structure Covers (A : Norm.Atlas n F.toFibre) (V W : P → ℝ) (π : Patches P) (C : ℕ) (x : Point n) (i : ℕ) (h : Mat n → ℝ) : Prop where
  abs_le : |h x.1| ≤ 1
  smooth : ContDiff ℝ 2 h
  two {R : ℝ} : Bounds R x → Two h x.1 (((i + 2) * R) ^ C)
  weight : Around A x fun p y => 0 < π.e i p → π.w i p = h y.1
  core : ((i + 2) ^ C * Thom.rho x) ^ 2 ≤ ‖yAt x‖ → Around A x fun p y => 0 < V p → h y.1 ≠ 0 → W p ≤ π.e i p
  active : (Around A x fun p _ => 0 < V p → π.e i p = 0) ∨ (∀ c : ℂ, HasForm A x (n - 1) (c.re • π.Θ i) (c • thomForm x)) ∧
    Thom.rho x ^ 4 ≤ (i + 2) ^ C * ‖yAt x‖ ∧
    ∃ γ ∈ A.Γ, ‖(Norm.translate γ.1 x).1‖ ≤ (i + 2) ^ C ∧ ∀ a b, ‖(Matrix.of (Norm.translate γ.1 x).1)⁻¹ a b‖ ≤ (i + 2) ^ C

structure IsFibreComponentAtlas (A : ι → Norm.Atlas n F.toFibre) (τ V W : P → ℝ) (π : Patches P) (f : ι → Mat n → ℂ) : Prop where
  apart {j k p x y} : (A j).At p x → (A k).At p y → x ∈ (A j).Ω → y ∈ (A k).Ω → j = k
  escape (i U) : IsFinite F W U → (∀ᶠ p in U, F.z p ≤ 2 * V p) → (∀ j, (A j).Escapes V U) → ∀ᶠ p in F.near F.z U, π.e i p = 0
  edge (i) : ∃ C : ℝ, ∀ (U) (l : ℕ), IsFinite F τ U → (∀ᶠ p in U, 0 < π.G i p ∧ l * F.z p < W p ∧ W p ≤ (l + 1) * F.z p) →
    ∃ j, ∃ x ∈ (A j).Ω, (A j).Converges U x ∧ HasForm (A j) x (n - 1) (π.Θ i) (thomForm x) ∧ Real.exp (-2 * l) ≤ C * Thom.rho x ∧
      Thom.rho x ≤ C * Real.exp (-l) ∧ ‖x.2.1‖ = 1 ∧ ‖x.1‖ ≤ C ∧ ∀ a b, ‖(Matrix.of x.1)⁻¹ a b‖ ≤ C
  covers : ∃ C, ∀ j, ∀ x ∈ (A j).points V, ∃ h : ℕ → Mat n → ℝ, HasSum (fun i => π.c i * h i x.1) (f j x.1).re ∧ ∀ i, Covers (A j) V W π C x i (h i)

end

end FormsAsCovers.Infinity.True
