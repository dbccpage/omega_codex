import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.LayerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Cyclic

noncomputable section

namespace PadicSections
namespace G

open B

theorem cusp_group_cyclic_on_layer : CuspGroupCyclicOnLayer := by
  intro k L A _ _ _ _ _ l n g hk hl hlk S hC Wp hWp N hN
  obtain ⟨hfd, hgal⟩ := hN
  have := hfd
  have : Normal L N := IsGalois.to_normal
  have hHo : IsOpen ((N.fixingSubgroup : Subgroup (towerGaloisGroup₂ k L A l (Set.range S))) :
      Set (towerGaloisGroup₂ k L A l (Set.range S))) := N.fixingSubgroup_isOpen
  have hHn : (N.fixingSubgroup : Subgroup (towerGaloisGroup₂ k L A l (Set.range S))).Normal := by
    refine ⟨fun τ hτ σ => ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
    intro y hy
    have hy' : (σ⁻¹ : towerGaloisGroup₂ k L A l (Set.range S)) y ∈ N := by
      have hc := AlgEquiv.restrictNormal_commutes (σ⁻¹ : towerGaloisGroup₂ k L A l (Set.range S)) N ⟨y, hy⟩
      change _ = (σ⁻¹ : towerGaloisGroup₂ k L A l (Set.range S)) y at hc
      rw [← hc]
      exact SetLike.coe_mem _
    have h1 := hτ _ hy'
    change σ (τ (σ⁻¹ y)) = y
    rw [h1]
    exact AlgEquiv.apply_symm_apply σ y
  obtain ⟨x, hx⟩ := cuspGroupCyclicModOpen_holds k L A l n g hk hl hlk S hC _ hHo hHn Wp hWp
  set H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)) := N.fixingSubgroup with hHdef
  have hxmem : x ∈ twStab Wp ⊔ H := by
    rw [hx]; exact Subgroup.mem_sup_left (Subgroup.subset_closure rfl)
  have hxmem' : x ∈ ((twStab Wp ⊔ H : Subgroup _) : Set (towerGaloisGroup₂ k L A l (Set.range S))) := hxmem
  rw [Subgroup.mul_normal] at hxmem'
  obtain ⟨s, hs, h, hh, hsh⟩ := hxmem'
  refine ⟨s, hs, fun τ hτ => ?_⟩
  have hτmem : τ ∈ ((Subgroup.closure {x} ⊔ H : Subgroup _) : Set (towerGaloisGroup₂ k L A l (Set.range S))) := by
    rw [← hx]; exact Subgroup.mem_sup_left hτ
  rw [Subgroup.mul_normal, ← Subgroup.zpowers_eq_closure] at hτmem
  obtain ⟨a, ⟨m, rfl⟩, h1, hh1, rfl⟩ := hτmem
  refine ⟨m, fun y hy => ?_⟩
  have hq : (QuotientGroup.mk (x ^ m * h1) : towerGaloisGroup₂ k L A l (Set.range S) ⧸ H) =
      QuotientGroup.mk (s ^ m) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h1).2 hh1, mul_one, QuotientGroup.mk_zpow,
      QuotientGroup.mk_zpow, ← hsh, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).2 hh, mul_one]
  rw [QuotientGroup.eq] at hq
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hq y hy
  have : (x ^ m * h1) y = (x ^ m * h1) (((x ^ m * h1)⁻¹ * s ^ m) y) := by rw [hfix]
  rw [this]
  change (x ^ m * h1) ((x ^ m * h1)⁻¹ ((s ^ m) y)) = (s ^ m) y
  exact AlgEquiv.apply_symm_apply _ _

end G
end PadicSections
