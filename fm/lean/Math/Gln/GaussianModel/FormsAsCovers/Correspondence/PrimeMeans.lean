import Gln.GaussianModel.Foundations.Graphs.Boxes.Profile
import Gln.GaussianModel.Foundations.Flow.HaarVolume
import Gln.GaussianModel.Foundations.Ideles.Defs

noncomputable section
namespace FormsAsCovers.Close
open GaussianFoundations Filter Topology MeasureTheory Polynomial
open GaussianFoundations.Ideles (Place pnorm DegOne)
variable {F : Type} [Field F] [NumberField F] {Z : Flow}

def classMean (ψ : Z → ℝ) (θ : Z) : ℝ := ∫ g in Z.pos ⁻¹' Set.Icc 0 1, ψ (g * θ * g⁻¹)

def mean (Fr : DegOne F → Z) (b : Place F → ℝ) (ψ : Z → ℝ) : ℝ :=
  ∑' v : DegOne F, Real.log (pnorm v.1) / pnorm v.1 * b v * classMean ψ (Fr v)

def Spreads (Fr : DegOne F → Z) (b : Place F → ℝ) (m : ℝ) : Prop := ∀ ⦃φ : Z → ℝ⦄, Continuous φ → HasCompactSupport φ →
  Tendsto (fun x => mean Fr b (Z.shift (Z.real x) φ)) atTop (𝓝 (m * ∫ z, φ z))

structure IsChebotarev (Fr : DegOne F → Z) : Prop where
  pos (v) : Z.pos (Fr v) = Real.log (pnorm v.1)
  spreads : Spreads Fr 1 1

variable (F) in
structure Recurrence where
  h : DegOne F → ℂ[X]
  degree : ℕ
  good : ∀ᶠ v in cofinite, (h v).natDegree ≤ degree ∧ ∀ z, (h v).IsRoot z → ‖z‖ = 1

structure Recurrence.Holds (R : Recurrence F) (Fr : DegOne F → Z) (f : Z → ℝ) : Prop where
  continuous : Continuous f
  eq : ∀ᶠ v in cofinite, ∀ θ, IsConj (Fr v) θ → ∀ σ, ((R.h v).sum fun j c => c * f (θ ^ j * σ)) = 0

structure Weights where
  m : ℕ
  c (L : ℝ) : Fin m → ℝ
  bounded : ∃ C, ∀ L j, |c L j| ≤ C
  sum (L) : ∑ j, c L j = 1

namespace Weights
variable (w : Weights)

def far (L : ℝ) (φ : Z → ℝ) : Z → ℝ := ∑ j, w.c L j • Z.shift (Z.real ((j.1 + 1) * L)) φ

def Recovers (f : Z → ℝ) : Prop := ∀ L σ, ∑ j, w.c L j * f (σ * Z.real ((j.1 + 1) * L)) = f σ

end Weights

def IsSmall (b : Place F → ℝ) : Prop := ∀ R, ∃ (Z : Flow) (Fr : DegOne F → Z) (w : Weights) (φ : Z → ℝ) (𝒰 : Filter ℝ),
  (∀ v, Z.pos (Fr v) = Real.log (pnorm v.1)) ∧ Continuous φ ∧ HasCompactSupport φ ∧ ∫ z, φ z = 1 ∧ 𝒰.NeBot ∧ 𝒰 ≤ atTop ∧
    ∀ σ, |Z.pos σ| ≤ R → ∀ᶠ L in 𝒰, mean Fr b (w.far L (Z.shift σ φ)) ≤ 1 / 3

end FormsAsCovers.Close
