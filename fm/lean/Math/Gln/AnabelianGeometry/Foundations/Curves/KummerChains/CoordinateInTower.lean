import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.MoebiusUnit
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove

noncomputable section

namespace PadicSections
namespace G
namespace KummerCoordinateInTower

open ChainInvariant MoebiusChainField GenusZeroSpecialisation HR ChainInductionGaloisAction MoebiusCoordinateInTower B

variable {k : Type} [Field k]

theorem ne_algebraMap_of_TC₂ (y : AlgebraicClosure (RatFunc k)) (hT : GeneratesRationalCoordinate y) (c : k) : y ≠ algebraMap k _ c := by
  rintro rfl
  have hs : Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {algebraMap k _ c} =
      ((algebraMap k (AlgebraicClosure (RatFunc k))).fieldRange : Set _) := by
    rw [RingHom.coe_fieldRange, Set.union_eq_left, Set.singleton_subset_iff]
    exact ⟨c, rfl⟩
  unfold GeneratesRationalCoordinate at hT
  rw [hs, Subfield.closure_eq] at hT
  obtain ⟨c', hc'⟩ := hT
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))] at hc'
  have hX := (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).injective hc'
  exact RatFunc.transcendental_X (hX ▸ isAlgebraic_algebraMap c')

theorem moebius_ne_zero_of_TC (y : AlgebraicClosure (RatFunc k)) (hT : GeneratesRationalCoordinate y) (al be : Option k) (hne : al ≠ be) :
    moebiusCoordinate al be y ≠ 0 := by
  have hs : ∀ c : k, y - algebraMap k _ c ≠ 0 := fun c => sub_ne_zero.2 (ne_algebraMap_of_TC₂ y hT c)
  cases al with
  | some x =>
    cases be with
    | some b => exact div_ne_zero (hs x) (hs b)
    | none => exact hs x
  | none =>
    cases be with
    | some b => exact one_div_ne_zero (hs b)
    | none => exact absurd rfl hne

end KummerCoordinateInTower
end G
end PadicSections

namespace PadicSections
namespace G

open ChainInvariant MoebiusChainField GenusZeroSpecialisation HR ChainInductionGaloisAction MoebiusCoordinateInTower KummerCoordinateInTower B

set_option maxHeartbeats 1000000 in
theorem chainStepMemTower_holds : ChainStepMemTower := by
  intro k _ l n a hk hl hl0 hn ha y S hinv al be hal hbe hne z hzl
  obtain ⟨hy, hSf, hSn, hS3, hTy, hPy⟩ := hinv
  set Y : MarkedLineTower l a := ⟨y, hy⟩ with hYdef
  have hG : IsGalois (RatFunc k) (MarkedLineTower l a) := isGalois_proLTower _ _ _ _ _
  set E := IntermediateField.adjoin (RatFunc k) ({Y} : Set (MarkedLineTower l a)) with hE
  have hfd : FiniteDimensional (RatFunc k) E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral Y)
  set H := E.fixingSubgroup with hHdef
  have hH : IsOpen (H : Set (MarkedLineGaloisGroup l a)) := IntermediateField.fixingSubgroup_isOpen E
  have hFix : IntermediateField.fixedField H = E := InfiniteGalois.fixedField_fixingSubgroup E
  let _ := layerConstantAlgebra H
  have hL : IsFunField k (RatFunc k) := RatFuncLinearPrimes.isFunField
  have hF : IsFunField k (towerLayerField H) := isFunField_openLayer hk hL H hH
  have hb : twBase k (RatFunc k) (AlgebraicClosure (RatFunc k)) l :=
    ⟨hk, hL, inferInstance, inferInstance, hl, hl0⟩
  obtain ⟨zr, hzr⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hK := (towerKummerTheory_of_layerTowerEqTower twLayer k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a) hb zr hzr H hH 1).1
  have hcE : ∀ c : k, (cK c : MarkedLineTower l a) ∈ E := fun c => E.algebraMap_mem _
  have hYE : Y ∈ E := IntermediateField.mem_adjoin_simple_self _ Y
  have hmemE : moebiusInTower al be Y ∈ E := by
    cases al with
    | some x =>
      cases be with
      | some b => exact div_mem (sub_mem hYE (hcE x)) (sub_mem hYE (hcE b))
      | none => exact sub_mem hYE (hcE x)
    | none =>
      cases be with
      | some b => exact div_mem (one_mem _) (sub_mem hYE (hcE b))
      | none => exact hYE
  have hmemF : moebiusInTower al be Y ∈ IntermediateField.fixedField H := hFix ▸ hmemE
  set f0 : towerLayerField H := ⟨moebiusInTower al be Y, hmemF⟩ with hyp400
  have hmob := moebius_ne_zero_of_TC y hTy al be hne
  have hf0 : f0 ≠ 0 := by
    intro h
    apply hmob
    have := congrArg (fun q : towerLayerField H => (((q : MarkedLineTower l a)) : AlgebraicClosure (RatFunc k))) h
    simp only [hyp400] at this
    have e := coe_mobM_eq_mob (l := l) (a := a) al be Y
    rw [show ((Y : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = y from rfl] at e
    rw [← e, this]
    rfl
  obtain ⟨D, hD⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).2 f0 hf0
  have hmem : Units.mk0 f0 hf0 ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1) := by
    refine ⟨D, hD, fun V hV => ?_⟩
    rw [div_zero hF V _ D hD (MoebiusUnitOffBranchPlaces.off_unit H Y S hSn al be hal hbe hne hPy f0 rfl V hV)]
    exact dvd_zero _
  obtain ⟨r, hr⟩ := hK _ hmem
  have h1 : ((r : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) ^ l = z ^ l := by
    have := congrArg (fun q : MarkedLineTower l a => (q : AlgebraicClosure (RatFunc k))) hr
    simp only [pow_one, Units.val_mk0, hyp400] at this
    rw [hzl, show y = ((Y : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) from rfl, ← coe_mobM_eq_mob, ← this]
    rfl
  have hr0 : ((r : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl.ne_zero, hzl] at h1
    exact hmob h1.symm
  obtain ⟨c, hc⟩ := root_const hl.pos (z / (r : AlgebraicClosure (RatFunc k)))
    (by rw [div_pow, ← h1, div_self (pow_ne_zero _ hr0)])
  have hz : z = algebraMap k _ c * (r : AlgebraicClosure (RatFunc k)) := by
    rw [← hc, div_mul_cancel₀ _ hr0]
  rw [hz]
  refine mul_mem ?_ r.2
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))]
  exact (MarkedLineTower l a).algebraMap_mem _

end G
end PadicSections
