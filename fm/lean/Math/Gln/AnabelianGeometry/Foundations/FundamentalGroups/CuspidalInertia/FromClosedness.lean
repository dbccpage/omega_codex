import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.CyclicQuotientGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.OneSidedCuspStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.KrullHausdorff

noncomputable section

namespace PadicSections
namespace G

open B
open scoped Pointwise

def InertiaUnionOutsideClosed : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ N₀ : Subgroup (towerGaloisGroup₂ k L A l S), N₀.Normal → IsOpen (N₀ : Set (towerGaloisGroup₂ k L A l S)) →
      IsClosed {τ : towerGaloisGroup₂ k L A l S | ∃ W : towerPlace k L A l S, twOverSet k L S _ W.1 ∧
        ¬ twStab W ≤ N₀ ∧ τ ∈ twStab W}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cusp_second_half_of_inertia_closed (hCpt : InertiaUnionOutsideClosed) : CuspidalOfKilledByUnramified := by
  intro k L A _ _ _ _ _ l S hb hC g hg1 hkill
  obtain ⟨_, hcpt, htd, hidx⟩ := galois_towerGroup_isProL k L A l S hb
  have : T2Space (towerGaloisGroup₂ k L A l S) := t2Space_tower_galois_group k L A l S hb.2.2.2.1
  obtain ⟨N0', hN0'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g)) (fun h => hg1 (Set.mem_singleton_iff.1 h).symm)
  set N0 : Subgroup (towerGaloisGroup₂ k L A l S) := N0'.toOpenSubgroup.toSubgroup with hyp217
  have hN0n : N0.Normal := N0'.isNormal'
  have hN0o : IsOpen (N0 : Set (towerGaloisGroup₂ k L A l S)) := N0'.toOpenSubgroup.isOpen
  have hgN0 : g ∉ N0 := fun h => hN0' h rfl
  set U := {τ : towerGaloisGroup₂ k L A l S | ∃ W : towerPlace k L A l S, twOverSet k L S _ W.1 ∧
    ¬ twStab W ≤ N0 ∧ τ ∈ twStab W} with hUdef
  have hUc := hCpt k L A l S hb N0 hN0n hN0o
  have step : ∀ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal → IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) →
      N ≤ N0 → ∃ u ∈ U, u⁻¹ * g ∈ N := by
    intro N hNn hNo hle
    set H := N ⊔ Subgroup.zpowers g with hHdef
    have hgH : g ∈ H := Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
    have hHo : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isOpen_mono le_sup_left hNo
    have hN'n : (N.subgroupOf H).Normal := Subgroup.normal_subgroupOf
    have hg' : (⟨g, hgH⟩ : H) ∉ N.subgroupOf H :=
      fun h => hgN0 (hle (Subgroup.mem_subgroupOf.1 h))
    have hgen : ∀ h : H, ∃ n ∈ N.subgroupOf H, ∃ m : ℤ, h = n * (⟨g, hgH⟩ : H) ^ m := by
      intro h
      have hh : (h : towerGaloisGroup₂ k L A l S) ∈ (N : Set (towerGaloisGroup₂ k L A l S)) *
          ((Subgroup.zpowers g : Subgroup (towerGaloisGroup₂ k L A l S)) : Set (towerGaloisGroup₂ k L A l S)) := by
        rw [← Subgroup.normal_mul]; exact h.2
      obtain ⟨n, hn, z, hz, hnz⟩ := hh
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      refine ⟨⟨n, Subgroup.mem_sup_left hn⟩, Subgroup.mem_subgroupOf.2 hn, m, Subtype.ext ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_zpow]
      exact hnz.symm
    obtain ⟨b, hbN⟩ := hidx N hNn hNo
    have hcard : Nat.card (H ⧸ N.subgroupOf H) ∣ l ^ b := by
      rw [← hbN]
      exact Subgroup.relIndex_dvd_index_of_le le_sup_left
    have hY : ∀ ch : H →* Multiplicative (ZMod l), N.subgroupOf H ≤ ch.ker →
        (∀ y ∈ {h : H | ∃ W : towerPlace k L A l S, (h : towerGaloisGroup₂ k L A l S) ∈ twStab W}, ch y = 1) →
        ch ⟨g, hgH⟩ = 1 := by
      intro ch hN hYk
      have hNo' : IsOpen ((N.subgroupOf H : Subgroup H) : Set H) := by
        rw [Subgroup.coe_subgroupOf]
        exact hNo.preimage continuous_subtype_val
      exact hkill H hgH hHo ch (Subgroup.isOpen_mono hN hNo') fun W h hh => hYk h ⟨W, hh⟩
    obtain ⟨τ, ⟨W, hτW⟩, m, hm⟩ := exists_pow_inv_mul_mem_of_characters (N.subgroupOf H) l hb.2.2.2.2.1 ⟨g, hgH⟩ hg'
      hgen b hcard _ hY
    have hm' : ((τ : towerGaloisGroup₂ k L A l S) ^ m)⁻¹ * g ∈ N := by
      have := Subgroup.mem_subgroupOf.1 hm
      simpa using this
    have hgeq : g = (τ : towerGaloisGroup₂ k L A l S) ^ m * (((τ : towerGaloisGroup₂ k L A l S) ^ m)⁻¹ * g) := by group
    have hov : twOverSet k L S _ W.1 := by
      by_contra hno
      have h1 := (towerUnramifiedOutside_holds k L A l S hb).2.1 W hno
      rw [h1, Subgroup.mem_bot] at hτW
      apply hgN0
      have h2 := hm'
      rw [hτW, one_pow, inv_one, one_mul] at h2
      exact hle h2
    have hnl : ¬ twStab W ≤ N0 := by
      intro hle'
      apply hgN0
      rw [hgeq]
      exact N0.mul_mem (N0.pow_mem (hle' hτW) m) (hle hm')
    exact ⟨(τ : towerGaloisGroup₂ k L A l S) ^ m, ⟨W, hov, hnl, Subgroup.pow_mem _ hτW m⟩, hm'⟩
  by_contra hno
  have hgU : g ∉ U := fun ⟨W, h1, _, h3⟩ => hno ⟨W, h1, h3⟩
  have hVo : IsOpen ((fun h => g * h) ⁻¹' Uᶜ) :=
    hUc.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have hV1 : (1 : towerGaloisGroup₂ k L A l S) ∈ (fun h => g * h) ⁻¹' Uᶜ := by
    show g * 1 ∈ Uᶜ
    rw [mul_one]; exact hgU
  obtain ⟨N1, hN1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo hV1
  have hN1n : N1.toOpenSubgroup.toSubgroup.Normal := N1.isNormal'
  obtain ⟨u, hu, hn⟩ := step (N1.toOpenSubgroup.toSubgroup ⊓ N0) inferInstance
    (N1.toOpenSubgroup.isOpen.inter hN0o) inf_le_right
  have h1 : (u⁻¹ * g)⁻¹ ∈ N1.toOpenSubgroup.toSubgroup := inv_mem hn.1
  have h2 := hN1 h1
  have e : g * (u⁻¹ * g)⁻¹ = u := by group
  simp only [Set.mem_preimage, Set.mem_compl_iff] at h2
  rw [e] at h2
  exact h2 hu

end G
end PadicSections

end
