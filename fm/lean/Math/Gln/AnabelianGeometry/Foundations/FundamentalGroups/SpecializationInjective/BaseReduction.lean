import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.ReductionDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.ReductionCriterion

noncomputable section

namespace PadicSections
namespace G

open B

theorem bottomLayer_isReduction : BottomLayerIsReduction := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC0 hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb hCb
  obtain ⟨x, hxt, -⟩ := hCb.1.2.1
  refine isNonconstantReductionOver_of_notMem_range O W hW x ?_
  rintro ⟨y, rfl⟩
  exact hxt (isAlgebraic_algebraMap y)

end G
end PadicSections
