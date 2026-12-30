import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Main
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.MainKummer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumConstruction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.FinitelyGenerated
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ResidueSequence.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.QuotientIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.CanonicalGeneratorConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusPower.PowerFixesPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Monotone
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.RelativeTransitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTwist.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSeparation.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.HyperbolicLayer

namespace PadicSections
namespace G

theorem towerKummerTheory_of_layerTowerEqTower (hL : LayerTowerEqTower) : TowerKummerTheory := towerKummer_of_layer_index hL kummerRamificationIndex_holds

theorem twDatumC_close (hL : LayerTowerEqTower) (hN : DatumNormProperty) (hR : TowerDatumRankCondition) : TwDatumC :=
  twDatumC_of galois_towerGroup_isProL (towerGroup_insert_topologically_fg_of_kummer_of_hurwitz (towerKummerTheory_of_layerTowerEqTower hL) kummerCoverHurwitzFormula_holds) canonical_inertia_generators (tower_quotient_by_inertia_of_canonicalGenerator canonical_inertia_generators)
    (datum_schreierProperty_of_kummer_of_hurwitz (towerKummerTheory_of_layerTowerEqTower hL) kummerCoverHurwitzFormula_holds) (datum_residueProperty_of_kummer_of_canonicalGenerator (towerKummerTheory_of_layerTowerEqTower hL) canonical_inertia_generators twCanConj) hN hR

theorem twSub_close (hL : LayerTowerEqTower) (hRes : RestrictionToUnramifiedTower) (hFr : FrobeniusRestrictsToUnramifiedTower) :
    matchRestrictsToLayer :=
  match_restricts_to_layer hRes hFr (towerKummerTheory_of_layerTowerEqTower hL)

theorem twBig_close (hL : LayerTowerEqTower) : ExistsNormalLayerGenusTwoLe := twBig_of (towerKummerTheory_of_layerTowerEqTower hL)

theorem twStep_close (hL : LayerTowerEqTower) (hN : DatumNormProperty) (hR : TowerDatumRankCondition) (hPL : frobeniusPowActsProL)
    (hEig : TwEigC) (hPt : matchFixedPlaceTransfer) (hPu : frobeniusPush) (hOut : ∀ l, cuspPreservingIsoLift l) :
    matchExtendsByPlace :=
  twStep_of frobenius_pow_fixes_place hPL stepgluConj_holds towerMonotoneRestrictionOnto_holds towerTransitiveOnPlaces_holds towerRelativeTransitive_holds
    inertiaRestrictionSurjective_holds proLTower_extension (inertiaGroupsSeparated_of_character_datum (twDatumC_close hL hN hR)) (twDatumC_close hL hN hR)
    hEig hPt tower_match_twist hPu hOut

theorem twBlockOneC_close (hL : LayerTowerEqTower) (hN : DatumNormProperty) (hR : TowerDatumRankCondition) (hEig : TwEigC) :
    TwBlockOneC :=
  ⟨twDatumC_close hL hN hR, hEig, twBig_close hL⟩

end G
end PadicSections
