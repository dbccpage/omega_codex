import algebraic_geometry.pel_moduli.integral_model.ConstructionCapstone
import algebraic_geometry.pel_moduli.integral_model.HodgeComparisonCapstone
import algebraic_geometry.isogenies.neighbor_counting.EstablishedTorsionQuotient
import algebraic_geometry.hodge_conjecture.cm_extraction.Mem
import analysis.hodge_theory.decomposition.Constructions

/-! # Established Geometric -/

namespace OAI.AlgebraicGeometry.HodgeConjecture.HeckeCycles.EstablishedGeometric.CM

noncomputable section

/-! Complete Albanese, Hodge comparison, Hodge decomposition and finite
etale parameter inputs. HodgeDecomposition retains every degree and filtration clause. -/

universe u

theorem albanese : PELModuli.IntegralModel.Albanese.ConstructionInput :=
  PELModuli.IntegralModel.ConstructionCapstone.provedConstructionInput

theorem albanese_hodge_comparison : PELModuli.IntegralModel.AlbaneseCohomology.HodgeComparisonInput :=
  PELModuli.IntegralModel.HodgeComparisonCapstone.provedHodgeComparisonInput

theorem hodge_decomposition : CMExtraction.Mem.HodgeDecompositionInput :=
  Analysis.HodgeTheory.Decomposition.Constructions.hodge_decomposition_and_filtration

theorem torsion_parameters : AbelianScheme.IsogenyQuotient.Unit.Construction.TorsionQuotientInput :=
  Isogenies.NeighborCounting.EstablishedTorsionQuotient.fullTorsionQuotientInput

end

end OAI.AlgebraicGeometry.HodgeConjecture.HeckeCycles.EstablishedGeometric.CM
