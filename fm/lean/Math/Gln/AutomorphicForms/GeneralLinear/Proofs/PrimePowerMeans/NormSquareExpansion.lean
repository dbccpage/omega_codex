import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.HeckeLinearity
import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.Means

open NumberField IsDedekindDomain RamanujanSelberg Polynomial Filter Topology Set
open scoped Classical NNReal ENNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.NormSquareExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.LargePlaceSets GeneralLinearForms.PrimePowerMeans

theorem sq_sum {B : Type} (s : Finset B) (x g : B → ℂ) :
    ((‖∑ c ∈ s, x c * g c‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s ×ˢ s, (x i.1 * conj (x i.2)) * (g i.1 * conj (g i.2)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul]; ring

end GeneralLinearForms.Proofs₂.NormSquareExpansion
