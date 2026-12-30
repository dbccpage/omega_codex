import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.OpenOfFiniteFixedField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.FixedField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.FiniteCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.InductionStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniOpenByKummer

open B

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem frattiniSeriesIsOpen_of_towerKummerTheory (hK1 : UltralimitFunctionField.TowerGaloisKummerGenerated) (hPA : UltralimitFunctionField.PicAll) (hK : TowerKummerTheory) : FrattiniOpenness.FrattiniSeriesIsOpen := by
  intro k L A _ _ _ _ _ p l hk hp hpp hlp hlne hL hA halg T hT j
  haveI := hk
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlne ((Nat.prime_dvd_prime_iff_eq hpp hlp).mp h).symm
  haveI hG : IsGalois L (twT k L A l T) := (hK1 k L A l T hk hL hA halg hlp hl0 hT).1
  have hB : twBase k L A l := ⟨hk, hL, hA, halg, hlp, hl0⟩
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hlp hl0
  induction j with
  | zero =>
    rw [FrattiniFrame.frattiniSeries₂]
    simp
  | succ j ih =>
    have hc := FrattiniClosedOpen.isClosed_frattiniSeries (towerGaloisGroup₂ k L A l T) l j
    have hn := FrattiniFrame.frattiniSeries_normal (towerGaloisGroup₂ k L A l T) l j
    haveI := NormalOpenSubgroupFixedField.fd_of _ hc ih
    letI := layerConstantAlgebra (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l T) l j)
    have hfin := NormalOpenSubgroupFixedField.sh_fin hT _ hc hn ih
    have hF : IsFunField k (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l T) l j)) := isFunField_openLayer hk hL _ ih
    obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base k (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l T) l j)) hF).1
    have hP : PicHyp k (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l T) l j)) :=
      (hPA k (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l T) l j)) p l g hk hpp hp hlp hlne hF hg).1
    have hch := FiniteCharactersOpenSubgroup.finite_characters_of_isOpen hK hB z hz _ ih hfin hF hP
    have hfd := FrattiniStepFiniteDegree.step_fd halg hlp hz _ hch
    have heq := (hK1 k L A l T hk hL hA halg hlp hl0 hT).2 j
    haveI : FiniteDimensional L (UltralimitFunctionField.FrattiniLayerField k L A l (j + 1) T) := by rw [heq]; exact hfd
    exact FrattiniClosedOpen.open_of_fin _ (FrattiniClosedOpen.isClosed_frattiniSeries _ l (j + 1)) this

end FrattiniOpenByKummer
end G
end PadicSections
