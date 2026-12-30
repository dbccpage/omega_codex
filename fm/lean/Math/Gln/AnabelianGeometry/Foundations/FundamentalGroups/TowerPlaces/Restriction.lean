import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Action
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem ptAvgLe {H N : Subgroup (towerGaloisGroup₂ k L A l S)} (hNH : N ≤ H) :
    IntermediateField.fixedField H ≤ IntermediateField.fixedField N := fun y hy =>
  (IntermediateField.mem_fixedField_iff _ _).mpr fun n hn =>
    (IntermediateField.mem_fixedField_iff _ _).mp hy n (hNH hn)

def ptAvgIncl {H N : Subgroup (towerGaloisGroup₂ k L A l S)} (hNH : N ≤ H) : towerLayerField H →+* towerLayerField N :=
  (IntermediateField.inclusion (ptAvgLe hNH)).toRingHom

theorem ptAvgAlgN (K : Subgroup (towerGaloisGroup₂ k L A l S)) : Algebra.IsAlgebraic L (towerLayerField K) := by
  haveI := isGalois_proLTower k L A l S
  exact ⟨fun x => (IntermediateField.isAlgebraic_iff).mpr
    (Algebra.IsAlgebraic.isAlgebraic (x : twT k L A l S))⟩

def ptAvgRes {H N : Subgroup (towerGaloisGroup₂ k L A l S)} (hNH : N ≤ H) (V : layerPlaces N) : layerPlaces H :=
  ⟨V.1.comap (ptAvgIncl hNH), fun c => by
    rw [ValuationSubring.mem_comap]
    have : ptAvgIncl hNH (@algebraMap k _ _ _ (layerConstantAlgebra H) c) = @algebraMap k _ _ _ (layerConstantAlgebra N) c :=
      Subtype.ext rfl
    rw [this]; exact V.2.1 c, fun h => V.2.2 (by
      haveI := ptAvgAlgN N
      apply ptAvgVal_top (F := L) V.1
      ext a
      simp only [ValuationSubring.mem_top, iff_true, ValuationSubring.mem_comap]
      have h1 : algebraMap L (towerLayerField N) a = ptAvgIncl hNH (algebraMap L (towerLayerField H) a) :=
        Subtype.ext rfl
      rw [h1]
      have : algebraMap L (towerLayerField H) a ∈ V.1.comap (ptAvgIncl hNH) := by
        rw [h]; exact ValuationSubring.mem_top _
      exact this)⟩

theorem ptAvgRes_mem {H N : Subgroup (towerGaloisGroup₂ k L A l S)} (hNH : N ≤ H) (V : layerPlaces N)
    (x : towerLayerField H) : x ∈ (ptAvgRes hNH V).1 ↔ ptAvgIncl hNH x ∈ V.1 := Iff.rfl

theorem ptAvgRes_push {H N : Subgroup (towerGaloisGroup₂ k L A l S)} (hNH : N ≤ H)
    (e : twT k L A l S ≃+* twT k L A l S) (hN : ptStab N e) (hH : ptStab H e)
    (hk : ptAvgKOnto e) (V : layerPlaces N) :
    ptAvgRes hNH (ptAvgPush N e hN hk V) = ptAvgPush H e hH hk (ptAvgRes hNH V) := by
  apply layerPlaces_ext
  intro x
  rw [ptAvgRes_mem, ptAvgPush_mem, ptAvgPush_mem, ptAvgRes_mem]
  have : (ptAvgEq N e hN).symm (ptAvgIncl hNH x) = ptAvgIncl hNH ((ptAvgEq H e hH).symm x) :=
    Subtype.ext rfl
  rw [this]

theorem layerPlace_restrict_push_of_mem {H N : Subgroup (towerGaloisGroup₂ k L A l S)} (hNH : N ≤ H) (g : towerGaloisGroup₂ k L A l S)
    (hg : g ∈ H) (hN : ptStab N g.toRingEquiv) (V : layerPlaces N) :
    ptAvgRes hNH (ptAvgPush N g.toRingEquiv hN (ptAvgKOntoG g) V) = ptAvgRes hNH V := by
  apply layerPlaces_ext
  intro x
  rw [ptAvgRes_mem, ptAvgPush_mem, ptAvgRes_mem]
  have : (ptAvgEq N g.toRingEquiv hN).symm (ptAvgIncl hNH x) = ptAvgIncl hNH x := by
    apply Subtype.ext
    show g.toRingEquiv.symm (x : twT k L A l S) = x
    rw [RingEquiv.symm_apply_eq]
    show (x : twT k L A l S) = g x
    exact ((IntermediateField.mem_fixedField_iff _ _).mp x.2 g hg).symm
  rw [this]

end G
end PadicSections
