import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.InertiaKilled
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.Finiteness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main

noncomputable section

namespace PadicSections
namespace G

open B

def UnramifiedCommonKernelOpen : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → ∀ z : ℕ → k, twRoots k l z →
    ∀ (r : ℕ) (Wc : Fin r → towerPlace k L A l S) (c : Fin r → towerGaloisGroup₂ k L A l S),
      (∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1) →
      (∀ i, twCan z (Wc i) (c i)) →
      ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      ∃ H' : Subgroup (towerGaloisGroup₂ k L A l S), ∃ hle : H' ≤ H, IsOpen (H' : Set (towerGaloisGroup₂ k L A l S)) ∧
        (H'.subgroupOf H).FiniteIndex ∧
        ∀ ch0 : H →* Multiplicative (ZMod l), IsOpen (ch0.ker : Set H) → UnramifiedCharacterTransfer.ur c H ch0 →
          ∀ (x : towerGaloisGroup₂ k L A l S) (hx : x ∈ H'), ch0 ⟨x, hle hx⟩ = 1

namespace UnramifiedCharacterKernel

theorem map_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type}
    [Group M] (H : Subgroup G) (hH : IsOpen (H : Set G)) (ch : H →* M)
    (hch : IsOpen (ch.ker : Set H)) : IsOpen ((ch.ker.map H.subtype : Subgroup G) : Set G) := by
  have : ((ch.ker.map H.subtype : Subgroup G) : Set G) = Subtype.val '' (ch.ker : Set H) := by
    ext x; simp
  rw [this]; exact hH.isOpenMap_subtype_val _ hch

end UnramifiedCharacterKernel

theorem unramifiedCommonKernelOpen_of_kummer (hK : TowerKummerTheory) : UnramifiedCommonKernelOpen := by
  classical
  intro k L A _ _ _ _ _ l S hT z hz r Wc c hWu hci H hH
  have hB : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  have hl : l.Prime := hT.2.2.2.2.2.1
  have : NeZero l := ⟨hl.ne_zero⟩
  have hfin0 := unramified_chars_finite_of_kummer hK k L A l S hB hT.2.1 H hH 1
  rw [pow_one] at hfin0
  set t := hfin0.toFinset
  set H' : Subgroup (towerGaloisGroup₂ k L A l S) := H ⊓ ⨅ ch ∈ t, ch.ker.map H.subtype
  have hle : H' ≤ H := inf_le_left
  refine ⟨H', hle, ?_, ?_, ?_⟩
  · have : (H' : Set (towerGaloisGroup₂ k L A l S)) =
        (H : Set _) ∩ ⋂ ch ∈ t, ((ch.ker.map H.subtype : Subgroup _) : Set _) := by
      simp [H', Subgroup.coe_iInf]
    rw [this]
    refine hH.inter (isOpen_biInter_finset fun ch hch => ?_)
    exact UnramifiedCharacterKernel.map_open H hH ch (hfin0.mem_toFinset.1 hch).1
  · have hfi := Subgroup.finiteIndex_iInf' (s := t) (fun ch : H →* Multiplicative (ZMod l) => ch.ker)
      (fun ch _ => inferInstance)
    refine Subgroup.finiteIndex_of_le (H := ⨅ ch ∈ t, ch.ker) ?_
    intro x hx
    rw [Subgroup.mem_subgroupOf]
    refine ⟨x.2, ?_⟩
    simp only [Subgroup.mem_iInf] at hx
    have h2 : (x : towerGaloisGroup₂ k L A l S) ∈ ⨅ ch ∈ t, ch.ker.map H.subtype := by
      simp only [Subgroup.mem_iInf]
      intro ch hch
      exact ⟨x, hx ch hch, rfl⟩
    exact h2
  · intro ch0 hch0 hur x hx
    have htw := UnramifiedCharacterCriterion.unramifiedCharacter_of_ur hB hz Wc c hWu hci H hH ch0 hch0 hur
    have hmem : ch0 ∈ t := hfin0.mem_toFinset.2 ⟨hch0, htw⟩
    have hx2 := (Subgroup.mem_inf.1 hx).2
    simp only [Subgroup.mem_iInf] at hx2
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 (hx2 ch0 hmem)
    have : (⟨x, hle hx⟩ : H) = y := Subtype.ext hyx.symm
    rw [this]; exact hy

theorem unramifiedCommonKernelOpen_holds : UnramifiedCommonKernelOpen := unramifiedCommonKernelOpen_of_kummer (towerKummerTheory_of_layerTowerEqTower twLayer)

end G
end PadicSections

end
