import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.Means
import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.ProductsAndLifts

open NumberField IsDedekindDomain RamanujanSelberg Polynomial Filter Topology Set
open scoped Classical NNReal ENNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.PrimePowerSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.LargePlaceSets GeneralLinearForms.PrimePowerMeans

section
variable {F : Type} [Field F] [NumberField F]
def PowerSumWeight (a : Sys F) (k : ℕ) (e : ℝ) (p : PlaceExponentPair F) : ℝ≥0 := (Qp p ^ (-(2 * e)) * ‖ps 1 a p‖ ^ (2 * k)).toNNReal
end

def LogNormSeriesDiverges : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (F : Type) [Field F] [NumberField F], ¬ Summable fun v : Pl F => Real.log (q v) * (q v)⁻¹
def PrimePowerLogSumsConverge : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ t : ℝ, 1 < t → Summable fun p : PlaceExponentPair F => Real.log (q p.1) * Qp p ^ (-t)) ∧
  ∀ (σ : ℝ) (n : ℕ), 0 < σ → 2 ≤ n * σ → Summable fun p : PlaceExponentPair F => if n ≤ (p.2 : ℕ) then Real.log (q p.1) * Qp p ^ (-σ) else 0

end GeneralLinearForms.PrimePowerSums
