import Gln.GaussianModel.FiniteCovers.AmbientClosure
import Gln.GaussianModel.Foundations.SlidingFunctions.Defs

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory Matrix
open Integers (PrimePlace placesOver)
open SlidingFunctions (weights)

structure Frame (Z : Flow) where
  D : ℕ
  ρ : Z →ₜ* Matrix (Fin D) (Fin D) ℝ
  form : Fin D → ℝ
  β : ℝ
  ρ_real (t) : ρ (Z.real t) = Real.exp (β * t) • 1

variable {Z : Flow}

namespace Frame
variable (M : Frame Z)

def row (ζ : Z) : Fin M.D → ℝ := M.form ᵥ* M.ρ ζ

def val (x : Fin M.D → ℝ) (ζ : Z) : ℝ := M.row ζ ⬝ᵥ x

theorem row_mul (ζ z) : M.row (ζ * z) = M.row ζ ᵥ* M.ρ z := by simp [row]
theorem val_mulVec (z x ζ) : M.val (M.ρ z *ᵥ x) ζ = M.val x (ζ * z) := by simp [val, row_mul, dotProduct_mulVec]
@[simp] theorem val_add (x y ζ) : M.val (x + y) ζ = M.val x ζ + M.val y ζ := dotProduct_add ..
@[simp] theorem val_sub (x y ζ) : M.val (x - y) ζ = M.val x ζ - M.val y ζ := dotProduct_sub ..
@[simp] theorem val_smul (c : ℝ) (x ζ) : M.val (c • x) ζ = c * M.val x ζ := dotProduct_smul ..
@[simp] theorem val_zero (ζ) : M.val 0 ζ = 0 := dotProduct_zero _
@[fun_prop] theorem continuous_row : Continuous M.row := continuous_const.matrix_vecMul M.ρ.continuous
@[fun_prop] theorem continuous_val (x) : Continuous (M.val x) := M.continuous_row.dotProduct continuous_const

end Frame

structure Small (E : Subfield ℝ) (H g : ℝ) : Prop where
  mem : g ∈ E
  integral : IsIntegral ℤ g
  le (σ : ℂ →+* ℂ) : ‖σ g‖ ≤ H

theorem Small.mono {E H H' g} (h : Small E H g) (l : H ≤ H') : Small E H' g := ⟨h.1, h.2, fun σ => (h.3 σ).trans l⟩

theorem Small.mul {E H H' g g'} (h : Small E H g) (k : Small E H' g') : Small E (H * H') (g * g') :=
  ⟨mul_mem h.1 k.1, h.2.mul k.2, fun σ => by
    simpa using mul_le_mul (h.3 σ) (k.3 σ) (norm_nonneg _) ((norm_nonneg _).trans (h.3 σ))⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z) {𝕜 : Type}

structure IsIntegralIn (E : Subfield ℝ) (f : Z → ℝ) : Prop where
  field : NumberField E
  small : ∃ C : ℕ, ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver D p, Small E (p ^ C) (f (T.θ (p, v)))

def Frame.Integral (M : Frame Z) : Prop := ∀ l, ∃ E g, IsIntegralIn T E fun ζ => M.row (ζ * g) l

variable (D) in
def Rarely (ξ : ℕ → ℝ) (B : ℝ) (P : ℕ → PrimePlace L → Prop) : Prop :=
  Tendsto (fun j => weights D {ω | |Real.log ω.1 - ξ j| ≤ B ∧ P j ω}) atTop (𝓝 0)

structure StaysBounded [Norm 𝕜] [MeasurableSpace 𝕜] (ξ : ℕ → ℝ) (ψ : ℕ → Z → 𝕜) : Prop where
  recedes : Tendsto ξ atTop atTop
  measurable (j) : Measurable (ψ j)
  bounded (B) : ∃ C, Rarely D ξ B fun j ω => C < ‖ψ j (T.θ ω)‖

def ConvergesTo [Dist 𝕜] (ξ : ℕ → ℝ) (ψ : ℕ → Z → 𝕜) (Φ : Z → 𝕜) : Prop :=
  ∀ B, ∀ ε > 0, Rarely D ξ B fun j ω => ε < dist (ψ j (T.θ ω)) (Φ (T.θ ω * (Z.real (ξ j))⁻¹))

def Frame.Reaches (M : Frame Z) (ξ : ℕ → ℝ) (ψ : ℕ → Z → UnitAddCircle) : Prop :=
  ∃ (x : ℕ → Fin M.D → ℝ) (C : ℝ), (∀ᶠ j in atTop, ‖x j‖ ≤ Real.exp (C * ξ j)) ∧
    ∀ B, ∀ ε > 0, Rarely D ξ B fun j ω => ε < dist (M.val (x j) (T.θ ω) : UnitAddCircle) (ψ j (T.θ ω))

structure IsFractional [NormedField 𝕜] (χ : 𝕜 →+ UnitAddCircle) : Prop where
  norm_le (x) : ‖χ x‖ ≤ ‖x‖
  dense : DenseRange χ
  base : ∃ b : ℕ, (b : 𝕜) ≠ 0 ∧ ‖(b : 𝕜)‖ ≠ 1

def Frame.Superrigid [NormedField 𝕜] [MeasurableSpace 𝕜] (M : Frame Z) (χ : 𝕜 →+ UnitAddCircle) : Prop :=
  ∃ 𝒮 : Submodule 𝕜 C(Z, 𝕜), FiniteDimensional 𝕜 𝒮 ∧ (∀ Φ ∈ 𝒮, ∀ g, Φ.comp (.mulRight g) ∈ 𝒮) ∧
    ∀ ξ (ψ : ℕ → Z → 𝕜), StaysBounded T ξ ψ → (∀ u, M.Reaches T ξ fun j z => χ (u * ψ j z)) →
      ∃ Φ ∈ 𝒮, ∃ e : ℕ → ℕ, StrictMono e ∧ ConvergesTo T (ξ ∘ e) (ψ ∘ e) Φ

def Persists (E : Subfield ℝ) (f : Z → ℝ) (ξ : ℕ → ℝ) (σ : ℕ → ℝ →+ ℝ) : Prop :=
  ∃ B, ∀ᶠ p : Nat.Primes in cofinite, ∀ N, ∃ η > 0, ∀ (r : Fin N → ℕ) (g : Fin N → ℝ), (∀ l, g l ∈ E ∧ IsIntegral ℤ (g l)) →
    (∀ᵐ v ∂placesOver D p, ∀ ζ, f ζ = ∑ l, g l * f (ζ * (T.θ (p, v) ^ r l)⁻¹)) →
      ∃ l, ¬Rarely D (ξ · - r l * Real.log p) B fun j ω => η < |σ j (g l * f (T.θ ω))|

end FiniteCoverTheory.Rigid
