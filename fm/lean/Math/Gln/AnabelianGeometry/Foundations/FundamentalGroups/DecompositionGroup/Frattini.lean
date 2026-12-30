import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DecompositionGroup.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.MaximalSubgroupNormal
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

theorem closedSubgroupEqTopOfIndex_holds : ClosedSubgroupEqTopOfIndex := by
  intro K _ l n a hl H hHc hH
  obtain ⟨hcpt, htd⟩ := compact_totallyDisconnected_towerGroup (HE.Cl K) (RatFunc (HE.Cl K))
    (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)
  by_contra hne
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ H := by
    by_contra h; push Not at h; exact hne (eq_top_iff.mpr fun x _ => h x)
  have hO : IsOpen {τ : MarkedLineGaloisGroup l a | σ * τ ∉ H} :=
    hHc.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : MarkedLineGaloisGroup l a) ∈ {τ : MarkedLineGaloisGroup l a | σ * τ ∉ H} := by simpa using hσ
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  set U0 : Subgroup (MarkedLineGaloisGroup l a) := U.toSubgroup
  have hUo : IsOpen (U0 : Set (MarkedLineGaloisGroup l a)) := U.isOpen'
  haveI hUn : U0.Normal := U.isNormal'
  obtain ⟨k, hk⟩ := towerGroup_open_normal_index_eq_pow (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K)))
    l (ptS a) hl U0 hUn hUo
  haveI : Finite (MarkedLineGaloisGroup l a ⧸ U0) := Subgroup.quotient_finite_of_isOpen U0 hUo
  have hQ : IsPGroup l (MarkedLineGaloisGroup l a ⧸ U0) := IsPGroup.of_card (by rw [← Subgroup.index_eq_card]; exact hk)
  set π := QuotientGroup.mk' U0
  have hHt : H.map π ≠ ⊤ := by
    intro ht
    have : π σ ∈ H.map π := by rw [ht]; exact Subgroup.mem_top _
    obtain ⟨h, hh, he⟩ := this
    have hu : σ⁻¹ * h ∈ U0 := QuotientGroup.eq.mp he.symm
    have := hU hu
    simp only [Set.mem_setOf_eq, mul_inv_cancel_left] at this
    exact this hh
  obtain ⟨M, hHM, hMn, hMi⟩ := PGroupNormalSubgroupPrimeIndex.exists_max hl hQ _ hHt
  apply hH (M.comap π)
  · apply Subgroup.isOpen_mono _ hUo
    intro x hx
    show π x ∈ M
    rw [show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]; exact M.one_mem
  · exact hMn.comap π
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective U0), hMi]
  · exact fun x hx => hHM ⟨x, hx, rfl⟩

end G
end PadicSections
