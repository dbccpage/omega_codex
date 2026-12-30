import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.TripodExampleStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.CompatibleRootsExistence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspInertia.CanonicalCuspElements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.CuspGroupInvariance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Surjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.FrobeniusData
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.FrobeniusExists
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.HypothesisTransfer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Statement

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

namespace ThreePointNormalisation

theorem ptNorm_a3 (K : Type) [Field K] : PtNorm (GenusZeroFrobeniusCriterion.a3 K) := by
  refine ⟨?_, fun i => ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [GenusZeroFrobeniusCriterion.a3]
  · fin_cases i <;> simp [GenusZeroFrobeniusCriterion.a3]

theorem fixed_a3 (K : Type) [Field K] : Fixed (GenusZeroFrobeniusCriterion.a3 K) := by
  intro g i
  fin_cases i <;> simp [GenusZeroFrobeniusCriterion.a3]

end ThreePointNormalisation

theorem nf0NonEmpty_of (hS : ExistsSpecialisationIsomorphism) : Nf0NonEmpty := by
  intro l hl K _ _
  have : IsTopologicalGroup (TowerAutPairGroup l (GenusZeroFrobeniusCriterion.a3 K)) := isTopologicalGroup_towerAutPairGroup l _
  have hcp : CompactSpace (TowerAutPairGroup l (GenusZeroFrobeniusCriterion.a3 K)) := compactSpace_towerAutPairGroup l _
  have ht2 : T2Space (TowerAutPairGroup l (GenusZeroFrobeniusCriterion.a3 K)) := towerPairGroup_t2Space l _
  have htd : TotallyDisconnectedSpace (TowerAutPairGroup l (GenusZeroFrobeniusCriterion.a3 K)) := totallyDisconnected_towerAutPairGroup l _
  refine ⟨hcp, ht2, htd, ?_⟩
  have hpn := ThreePointNormalisation.ptNorm_a3 K
  have hfx := ThreePointNormalisation.fixed_a3 K
  obtain ⟨ze, hze⟩ := existsCompatiblePrimitiveRoots_holds l hl K
  obtain ⟨c, hc, hcan⟩ := exists_canonical_cusp_elements K l 3 le_rfl (GenusZeroFrobeniusCriterion.a3 K) ze hl hpn hfx hze
  obtain ⟨S, hSf, hinn, hfr⟩ :=
    fr0Inst_of hS numberFieldFrobeniusExists_holds l 3 hl le_rfl K (GenusZeroFrobeniusCriterion.a3 K) hpn hfx ze hze c hc hcan
  have hk := keeps_cusps_of_fixed K l 3 (GenusZeroFrobeniusCriterion.a3 K) c hl hfx hc
  have hsu := galoisLiftsToTower_holds K l 3 (GenusZeroFrobeniusCriterion.a3 K) hl hfx
  refine ⟨c, S, genusZero_hypothesisTransfer_holds l 3 hl le_rfl K _ _ (towerPairProj l (GenusZeroFrobeniusCriterion.a3 K)) (towerPairProj l (GenusZeroFrobeniusCriterion.a3 K))
    (continuous_towerPairProj l _) hsu (continuous_towerPairProj l _) hsu c c hk hk ze hze S hSf hinn hinn
    (fun u hu hb => ?_)⟩
  obtain ⟨hl0, hF⟩ := hfr u hu hb
  refine ⟨hl0, abar u (GenusZeroFrobeniusCriterion.a3 K), abar u (GenusZeroFrobeniusCriterion.a3 K), hF, hF, RingEquiv.refl _, fun m => rfl,
    fun i => ?_⟩
  cases abar u (GenusZeroFrobeniusCriterion.a3 K) i <;> rfl

end G
end PadicSections
