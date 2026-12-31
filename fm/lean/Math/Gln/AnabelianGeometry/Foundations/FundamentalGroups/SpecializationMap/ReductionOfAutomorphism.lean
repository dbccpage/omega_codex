import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.StableRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.NormalRestriction

noncomputable section

namespace PadicSections
namespace G

open B

theorem GrdOne2Rho7_holds : TowerAutomorphismHasReduction := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb hCb hin σ
  obtain ⟨ρ, hρL, hρ⟩ := exists_residue_endomorphism_of_stable W σ (hSt σ)
  haveI := TowerBaseChangeRestriction.normal_proEllTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
    (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)
  obtain ⟨τ, hτ⟩ := exists_algEquiv_restrict_normal
    (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) ρ hρL
  refine ⟨τ, fun a h => ?_⟩
  rw [hτ]
  exact hρ a h

end G
end PadicSections
