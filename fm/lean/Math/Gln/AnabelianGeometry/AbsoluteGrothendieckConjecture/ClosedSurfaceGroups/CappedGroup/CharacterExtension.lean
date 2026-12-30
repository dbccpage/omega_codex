import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem character_modP_map_one {G : Type} [Group G] [TopologicalSpace G] {χ : G → ZMod p}
    (hχ : χ ∈ locallyConstantHomsZMod p G) : χ 1 = 0 := by
  have := hχ.2 1 1
  rw [mul_one] at this
  simpa using this

theorem character_modP_eq_of_inv_mul_eq_zero {G : Type} [Group G] [TopologicalSpace G] {χ : G → ZMod p}
    (hχ : χ ∈ locallyConstantHomsZMod p G) (x y : G) (h : χ (x⁻¹ * y) = 0) : χ x = χ y := by
  have h1 := hχ.2 x (x⁻¹ * y)
  rw [mul_inv_cancel_left, h, add_zero] at h1
  exact h1.symm

theorem exists_open_extension_characters_modP (G U0 : Subgroup F) (hU0 : IsOpen (U0 : Set F)) (hle : G ≤ U0)
    [Finite (locallyConstantHomsZMod p G)] :
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ G ≤ U ∧ U ≤ U0 ∧ ∀ χ ∈ locallyConstantHomsZMod p G,
      ∃ l' : F → ZMod p, isLocallyConstantHomOn p U l' ∧ ∀ x : G, l' x = χ x := by
  classical
  choose O hO hOe using fun χ : locallyConstantHomsZMod p G => isOpen_induced_iff.1 (χ.2.1.isOpen_fiber 0)
  have hW : IsOpen ((⋂ χ, O χ) ∩ (U0 : Set F)) := (isOpen_iInter_of_finite hO).inter hU0
  have h1W : (1 : F) ∈ (⋂ χ, O χ) ∩ (U0 : Set F) := by
    refine ⟨Set.mem_iInter.2 fun χ => ?_, U0.one_mem⟩
    have : (1 : G) ∈ Subtype.val ⁻¹' O χ := by
      rw [hOe]
      exact character_modP_map_one p χ.2
    exact this
  obtain ⟨N0, hN0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1W
  let N : Subgroup F := N0.toSubgroup
  have hNn : N.Normal := N0.isNormal'
  have hNo : IsOpen (N : Set F) := N0.isOpen'
  have hkey : ∀ χ ∈ locallyConstantHomsZMod p G, ∀ x y : G,
      (QuotientGroup.mk (x : F) : F ⧸ N) = QuotientGroup.mk (y : F) → χ x = χ y := by
    intro χ hχ x y hxy
    refine character_modP_eq_of_inv_mul_eq_zero p hχ x y ?_
    have h1 : ((x⁻¹ * y : G) : F) ∈ N := QuotientGroup.eq.1 hxy
    have h2 : (x⁻¹ * y : G) ∈ Subtype.val ⁻¹' O ⟨χ, hχ⟩ := Set.mem_iInter.1 (hN0 h1).1 ⟨χ, hχ⟩
    rw [hOe] at h2
    exact h2
  have hex : ∀ u ∈ G ⊔ N, ∃ x : G, (QuotientGroup.mk (x : F) : F ⧸ N) = QuotientGroup.mk u := by
    intro u hu
    have hu' : u ∈ ((G ⊔ N : Subgroup F) : Set F) := hu
    rw [Subgroup.mul_normal] at hu'
    obtain ⟨x, hx, m, hm, rfl⟩ := hu'
    exact ⟨⟨x, hx⟩, QuotientGroup.eq.2 (by simpa using hm)⟩
  let r : F → G := fun u => if h : u ∈ G ⊔ N then (hex u h).choose else 1
  have hr : ∀ u ∈ G ⊔ N, (QuotientGroup.mk (r u : F) : F ⧸ N) = QuotientGroup.mk u := by
    intro u hu
    simp only [r, dif_pos hu]
    exact (hex u hu).choose_spec
  refine ⟨G ⊔ N, Subgroup.isOpen_mono le_sup_right hNo, le_sup_left,
    sup_le hle fun z hz => (hN0 hz).2, fun χ hχ => ⟨fun u => χ (r u), ⟨?_, ?_⟩, ?_⟩⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hUo : IsOpen {y : (G ⊔ N : Subgroup F) | (x : F)⁻¹ * (y : F) ∈ N} :=
      hNo.preimage (continuous_const.mul continuous_subtype_val)
    have hxU : x ∈ {y : (G ⊔ N : Subgroup F) | (x : F)⁻¹ * (y : F) ∈ N} := by
      show (x : F)⁻¹ * (x : F) ∈ N
      rw [inv_mul_cancel]
      exact N.one_mem
    filter_upwards [hUo.mem_nhds hxU] with y hy
    refine hkey χ hχ _ _ ?_
    rw [hr _ y.2, hr _ x.2]
    exact (QuotientGroup.eq.2 hy).symm
  · intro u hu v hv
    rw [← hχ.2]
    refine hkey χ hχ _ _ ?_
    rw [hr _ (Subgroup.mul_mem _ hu hv), Subgroup.coe_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, hr _ hu, hr _ hv]
  · intro x
    exact hkey χ hχ _ _ (hr _ (Subgroup.mem_sup_left x.2))
end

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
