import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedLines.OpenGraph

namespace PadicSections
namespace G
namespace TowerRegulators

open B HR AffineCurveCorrespondences FermatCoverSystems MarkedLineTower₂ Classical

noncomputable section

def LineTowerMapIsConjugation : Prop := HPr fun p _ N => ∀ (F E : IntermediateField (K0 p) (Ω0 p)) C, FiniteDimensional (K0 p) F → FiniteDimensional (K0 p) E → Cor p 2 (⟨F, ∅⟩ : Cv (K0 p)) ⟨E, ∅⟩ C →
  (∀ q ∈ C, q.1⁻¹ * q.2 ∈ OrbifoldTripodKernel p N) → ∃ (β : G0 p) (U : Subgroup (G0 p)), IsOpen (U : Set (G0 p)) ∧ ∀ q ∈ C, q.1 ∈ U → β⁻¹ * q.1⁻¹ * β * q.2 ∈ GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p))

end

end TowerRegulators
end G
end PadicSections
