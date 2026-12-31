import Mathlib
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGalois.KA

structure Conj (F k : Type) [Field F] [Field k] [Algebra F k] where
  σ : k ≃ₐ[F] k
  inv : ∀ x, σ (σ x) = x
  fix : ∀ x, σ x = x ↔ x ∈ Set.range (algebraMap F k)
  ne : σ ≠ AlgEquiv.refl

variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

def bar (c : Conj F k) {m n : Type} (A : Matrix m n k) : Matrix m n k := A.map c.σ

def InSymmetricSpace (c : Conj F k) (s : Matrix (Fin N) (Fin N) k) : Prop := s * bar c s = 1

def IsUpperUnitriangular₆ (u : Matrix (Fin N) (Fin N) k) : Prop := (∀ i, u i i = 1) ∧ ∀ i j, j < i → u i j = 0

def superdiagonalSum (u : Matrix (Fin N) (Fin N) k) : k := ∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then u i j else 0

def IsRelevantOrbit (c : Conj F k) (s : Matrix (Fin N) (Fin N) k) : Prop :=
  ∀ (u v : Matrix (Fin N) (Fin N) k) (z : k), IsUpperUnitriangular₆ u → v * u = 1 → z * c.σ z = 1 →
    v * s * bar c u = z • s → superdiagonalSum u ∈ Set.range (algebraMap F k)

def sCirc (c : Conj F k) (N r : ℕ) (a : Matrix (Fin r) (Fin r) k) : Matrix (Fin N) (Fin N) k := of fun i j =>
  if h : i.val < r ∧ N - r ≤ j.val then a⁻¹ ⟨i.val, h.1⟩ ⟨j.val - (N - r), by omega⟩
  else if h : N - r ≤ i.val ∧ j.val < r then bar c a ⟨i.val - (N - r), by omega⟩ ⟨j.val, h.2⟩
  else if r ≤ i.val ∧ i.val < N - r ∧ i = j then 1 else 0

def lowMinor (s : Matrix (Fin N) (Fin N) k) (r : ℕ) (hr : r ≤ N) : k :=
  (of fun i j : Fin r => s ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩).det

def RelevantOrbitClassification : Prop := ∀ (F k : Type) [Field F] [Field k] [Algebra F k] (c : Conj F k) (N : ℕ), Odd N → (2 : F) ≠ 0 →
  ∀ s : Matrix (Fin N) (Fin N) k, InSymmetricSpace c s → IsRelevantOrbit c s →
    ∃ (u v : Matrix (Fin N) (Fin N) k) (z : k), IsUpperUnitriangular₆ u ∧ v * u = 1 ∧ z * c.σ z = 1 ∧
      (v * s * bar c u = z • 1 ∨ ∃ r, 1 ≤ r ∧ 2 * r < N ∧ ∃ a : Matrix (Fin r) (Fin r) k, IsUnit a.det ∧
        v * s * bar c u = z • sCirc c N r a)

def RelevantOrbitMinorIndex : Prop := ∀ (F k : Type) [Field F] [Field k] [Algebra F k] (c : Conj F k) (N r : ℕ), Odd N → 1 ≤ r →
  ∀ (hN : 2 * r < N) (a : Matrix (Fin r) (Fin r) k), IsUnit a.det →
    ∀ (u v : Matrix (Fin N) (Fin N) k) (z : k), IsUpperUnitriangular₆ u → v * u = 1 → z * c.σ z = 1 →
      let s := z • (v * sCirc c N r a * bar c u)
      lowMinor s r (by omega) ≠ 0 ∧ ∀ r' (_ : r < r') (h' : 2 * r' < N), lowMinor s r' (by omega) = 0

def TwistedStabiliserDescription : Prop := ∀ (F k : Type) [Field F] [Field k] [Algebra F k] (c : Conj F k) (N : ℕ) (δ : k)
  (e : Matrix (Fin N) (Fin N) F), c.σ δ = -δ → δ ≠ 0 → e * e = 0 →
  ∀ m : Matrix (Fin N) (Fin N) k, IsUnit m.det →
    ((1 + (2 * δ) • e.map (algebraMap F k)) * bar c m = m * (1 + (2 * δ) • e.map (algebraMap F k)) ↔
      ∃ g : Matrix (Fin N) (Fin N) F, m = g.map (algebraMap F k) +
        δ • (e.map (algebraMap F k) * g.map (algebraMap F k) - g.map (algebraMap F k) * e.map (algebraMap F k)))

section arch
instance instMeasurableSpaceSubtypeMatrixFinRealMemSubmonoidOrthogonalGroup (N : ℕ) : MeasurableSpace (Matrix.orthogonalGroup (Fin N) ℝ) := borel _
open scoped ComplexConjugate
variable {N : ℕ}
def lowLeft (h : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) (hj : j ≤ N) : ℂ :=
  (Matrix.of fun a b : Fin j => h ⟨N - j + a.val, by omega⟩ ⟨b.val, by omega⟩).det
def dMin (p : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) (hj : j ≤ N) : ℂ :=
  (Matrix.of fun a b : Fin (N - j) => p ⟨j + a.val, by omega⟩ ⟨j + b.val, by omega⟩).det
def qq (l : Fin N → ℤ) (h : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∏ j : Fin N, lowLeft h (j.val + 1) j.isLt ^
    (if hj : j.val + 1 < N then 2 * (l ⟨N - j.val - 1, by omega⟩ - l ⟨N - j.val - 2, by omega⟩) else 2 * l ⟨0, by omega⟩)
def vec (l : Fin N → ℤ) (h : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  qq l h * ∏ j : Fin N, if hj : 0 < j.val then
    (((dMin (h * h.conjTranspose) j.val j.isLt.le).re ^ (-1 - ((l j : ℝ) - l ⟨j.val - 1, by omega⟩)) : ℝ) : ℂ) else 1
def entrywiseNorm (M : Matrix (Fin N) (Fin N) ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖

def IncreasingWeightHaarBound : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (κ : ℕ), 0 < N → 1 ≤ κ → (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) →
  ∀ μ : MeasureTheory.Measure (Matrix.orthogonalGroup (Fin N) ℝ), MeasureTheory.IsProbabilityMeasure μ →
    μ.IsMulRightInvariant →
  ∃ C : ℝ, ∀ g : GL (Fin N) ℂ, ‖g.val.det‖ = 1 →
    ‖∫ o, vec l ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * g.val) ∂μ‖ ≤
      C * entrywiseNorm ((g⁻¹).val * g.val.map conj) ^ (-(κ : ℝ))
end arch

section hv
instance instMeasurableSpaceSubtypeMatrixFinComplexMemSubmonoidSpecialUnitaryGroup (N : ℕ) : MeasurableSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) := borel _
variable {N r : ℕ}
def tz (ζ : Circle) (g : Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := (ζ : ℂ) • (g : Matrix (Fin N) (Fin N) ℂ)
def gam (q : ℝ) (β β' : Fin r → ℂ) (s : ℂ) (t : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  let X : ℂ := (q : ℂ) ^ (-(1 / 2 + s))
  let Y : ℂ := (q : ℂ) ^ (-(1 / 2 - s))
  ∏ j, ((1 - (β j * X) • t).det * (1 - (β' j * X) • t.conjTranspose).det /
    ((1 - ((β j)⁻¹ * Y) • t.conjTranspose).det * (1 - ((β' j)⁻¹ * Y) • t).det))
def SplitRankinSelbergAsaiRatio (μ : MeasureTheory.Measure (Matrix.specialUnitaryGroup (Fin N) ℂ)) (ζ : Circle) (q : ℝ) (β β' : Fin r → ℂ)
    (s : ℂ) : ℂ :=
  (∏ j, ∏ j', (1 - β j * (β j')⁻¹ * (q : ℂ)⁻¹)⁻¹ * (1 - β' j * (β' j')⁻¹ * (q : ℂ)⁻¹)⁻¹) *
    (∫ g, gam q β β' s (tz ζ g) ∂μ) *
    ∏ j, ∏ j', (1 - (β j)⁻¹ * (β' j')⁻¹ * (q : ℂ) ^ (-(1 - 2 * s))) * (1 - β j * β' j' * (q : ℂ) ^ (-(1 + 2 * s)))

def SplitPlaceLargeRankBound : Prop := ∀ R : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r ≤ R, ∃ C : ℝ, ∀ (μ : MeasureTheory.Measure
    (Matrix.specialUnitaryGroup (Fin N) ℂ)), MeasureTheory.IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
  ∀ (ζ : Circle) (q : ℝ) (β β' : Fin r → ℂ), 2 ≤ q →
    (∀ j, ‖β j‖ ≤ q ^ (1 / 2 - 1 / ((R : ℝ) ^ 2 + 1)) ∧ ‖(β j)⁻¹‖ ≤ q ^ (1 / 2 - 1 / ((R : ℝ) ^ 2 + 1)) ∧
      ‖β' j‖ ≤ q ^ (1 / 2 - 1 / ((R : ℝ) ^ 2 + 1)) ∧ ‖(β' j)⁻¹‖ ≤ q ^ (1 / 2 - 1 / ((R : ℝ) ^ 2 + 1))) →
    ∃ P : Polynomial ℂ, (∀ s : ℂ, |s.re| < 1 / ((R : ℝ) ^ 2 + 1) → SplitRankinSelbergAsaiRatio μ ζ q β β' s = P.eval ((q : ℂ) ^ (-s))) ∧
      ∀ s : ℂ, 0 ≤ s.re → ‖P.eval ((q : ℂ) ^ (-s)) - 1‖ ≤ C * q ^ (-2 : ℝ)
end hv
end ArtinGalois.KA
