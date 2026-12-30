import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
open MeasureTheory
namespace LocalHarmonicAnalysis
def ReductionTheoryStatement (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop := ∀ (μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))) D,
  μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D μ → μ D < ⊤ ∧ Smoother (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (AutomorphicRepresentationsGL.𝒩 K (Fin n)) μ D
end LocalHarmonicAnalysis
