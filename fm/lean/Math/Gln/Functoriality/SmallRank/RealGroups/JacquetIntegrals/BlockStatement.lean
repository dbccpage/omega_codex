import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace UnitaryWhittaker
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
def BlockJacquetIntegralOfParity : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (lN : MeasureTheory.Measure (ArchUnipotent K m)) e l k
  (F : Par K m → ArchimedeanGL₃ K m → ℂ), lN.IsHaarMeasure → IsDiscreteSeriesBlockData k →
  (∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0) →
  (∀ c, Sect e l (bp k c) (F c) ∧ Blk k (F c)) →
  (∀ g, Differentiable ℂ fun c => F c g) → Continuous (Function.uncurry F) → ∃ J : Par K m → ArchimedeanGL₃ K m → ℂ,
    (∀ g, DifferentiableOn ℂ (fun c => J c g) (BlockParameterCone₂ k)) ∧ (∀ c ∈ BlockParameterCone₂ k, bp k c ∈ BlockParameterCone₂ 0 → J c = Jac lN (F c)) ∧
    ∀ c ∈ BlockParameterCone₂ k, ∃ C : ℝ, ∀ g, ‖J c g‖ ≤ C * phI (cn k c) g
end UnitaryWhittaker
