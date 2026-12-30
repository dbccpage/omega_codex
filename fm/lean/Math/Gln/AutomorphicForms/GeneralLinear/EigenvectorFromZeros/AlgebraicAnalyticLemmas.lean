import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def PartialFractionExpansions : Prop := ∀ (m : ℕ) (γ : Fin m → ℂ), 0 < m → Function.Injective γ → (∀ j, γ j ≠ 0) → ∃ c : Fin m → ℂ,
  (∀ n : ℕ, hs (fun i => (Finset.univ.val.map γ).esymm i) m n = ∑ j, c j * γ j ^ n) ∧
  (∀ n : ℕ, (-1) ^ m / (∏ j, γ j) * hs (fun i => (Finset.univ.val.map fun j => (γ j)⁻¹).esymm i) m n = -∑ j, c j * (γ j)⁻¹ ^ (n + m)) ∧
  ∀ r : ℕ, 0 < r → r < m → ∑ j, c j * (γ j)⁻¹ ^ r = 0
def St_disc : Prop := ∀ m : ℕ, ∃ (P : MvPolynomial (Fin m) ℂ) (d : ℕ), P ≠ 0 ∧ MvPolynomial.IsWeightedHomogeneous (fun i : Fin m => i.val + 1) P d ∧
  ∀ β : Fin m → ℂ, MvPolynomial.eval (fun i : Fin m => (Finset.univ.val.map β).esymm (i.val + 1)) P = 0 ↔ ¬ Function.Injective β
def St_dec : Prop := ∀ (R : Type) [Field R] (m : ℕ) (γ : GL (Fin (m + 1)) R) (d : Rˣ), γ.val (Fin.last m) (Fin.last m) = d → ∃ h : GL (Fin m) R,
  (∀ i j, h.val i j = (γ.val i.castSucc j.castSucc - γ.val i.castSucc (Fin.last m) * γ.val (Fin.last m) j.castSucc / d) / d) ∧
  γ = col m (fun i => γ.val i.castSucc (Fin.last m) / d) * (blockScalarDiagonal (m + 1) d * up m.le_succ h) * row fun j => γ.val (Fin.last m) j.castSucc / d
def St_swap : Prop := ∀ (R : Type) [Field R] (m : ℕ) (b r : Fin m → R) (d : Rˣ), (d : R) * (1 + ∑ i, r i * b i) = 1 → ∃ h : GL (Fin m) R,
  (∀ i j, h.val i j = ((if i = j then 1 else 0) + b i * r j) / d) ∧
  (col m b : GL (Fin (m + 1)) R) * row r = row (fun j => d * r j) * (blockScalarDiagonal (m + 1) d * up m.le_succ h) * col m fun i => d * b i
def LaplaceTransformBands : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (l : X → ℝ) (F : X → ℂ) (w : ℝ) (m : ℕ) (γ : Fin m → ℂ), 0 < m → Measurable l → 0 < w →
  Function.Injective γ → (∀ j, γ j ≠ 0) → (∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ) →
  (∀ j, ∀ y : ℂ, exp (y * w) * γ j = 1 → ∫ x, F x * exp (-y * l x) ∂μ = 0) → ∀ a b : ℝ,
  Summable (fun n : ℕ => hs (fun i => (Finset.univ.val.map γ).esymm i) m n * ∫ x in {x | l x ∈ Set.Icc (a + n * w) (b + n * w)}, F x ∂μ) ∧
  Summable (fun n : ℕ => hs (fun i => (Finset.univ.val.map fun j => (γ j)⁻¹).esymm i) m n * ∫ x in {x | l x ∈ Set.Icc (a - (n + m) * w) (b - (n + m) * w)}, F x ∂μ) ∧
  ∑' n : ℕ, hs (fun i => (Finset.univ.val.map γ).esymm i) m n * ∫ x in {x | l x ∈ Set.Icc (a + n * w) (b + n * w)}, F x ∂μ =
   (-1) ^ m / (∏ j, γ j) * ∑' n : ℕ, hs (fun i => (Finset.univ.val.map fun j => (γ j)⁻¹).esymm i) m n *
      ∫ x in {x | l x ∈ Set.Icc (a - (n + m) * w) (b - (n + m) * w)}, F x ∂μ

end GeneralLinearForms.EigenvectorFromZeros
