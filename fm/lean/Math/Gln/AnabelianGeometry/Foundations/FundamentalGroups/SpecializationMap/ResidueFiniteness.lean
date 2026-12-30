import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.FiniteResidueSpan

noncomputable section

namespace PadicSections
namespace G

open B

theorem GrdOne2Rho6_holds : LayerResiduesFinitelyGenerated := by
  intro _ _ p l n g _ _ _ k₁ L A _ _ _ _ _ _ _ _ S _ _ O _ _ W hW _
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb _ hin N hN
  haveI : FiniteDimensional L N := hN.1
  have hcomp : ∀ (c : L) (h : algebraMap L _ c ∈ W),
      ∃ r : IsLocalRing.ResidueField (towerRingComapBase W),
        algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField W)) r =
          (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
            (IsLocalRing.residue W) ⟨_, h⟩ := by
    intro c h
    refine ⟨IsLocalRing.residue (towerRingComapBase W) ⟨c, h⟩, ?_⟩
    change baseResidueToAlgebraicClosure W _ = _
    simp only [baseResidueToAlgebraicClosure, grdOneLM, grdOneResHom, RingHom.comp_apply,
      IsLocalRing.ResidueField.map_residue]
    rfl
  exact grdOne2Rho6Gen_fin W N
    ((algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
      (IsLocalRing.residue W)) hcomp _ hin

end G
end PadicSections
