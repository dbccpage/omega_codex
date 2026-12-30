import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Kernel

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem map_mem_procyclic_map₃ {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] (f : G →* G') (hf : Continuous f) {x z : G} (hz : z ∈ Cyc x) :
    f z ∈ Cyc (f x) :=
  procyclic_le_of_isClosed₂ (W := (Cyc (f x)).comap f) ((cyc_closed _).preimage hf) (mem_procyclic_self₃ (f x)) hz

theorem exists_mem_procyclic_map_eq {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G'] (f : G →* G') (hf : Continuous f) {x : G} {w : G'}
    (hw : w ∈ Cyc (f x)) : ∃ z ∈ Cyc x, f z = w := by
  have hc : IsClosed (((Cyc x).map f : Subgroup G') : Set G') := by
    rw [Subgroup.coe_map]
    exact hf.isClosedMap _ (cyc_closed x)
  exact procyclic_le_of_isClosed₂ hc ⟨x, mem_procyclic_self₃ x, rfl⟩ hw

namespace GmDat
variable (D : GmDat p)

theorem gm_cusp (γ : D.gm_Q) : γ ∈ Cusp (fun a : Fin D.m => D.cappedProjectionHom (D.y a.castSucc)) ↔
    ∃ u ∈ D.U, u ∈ Cusp D.X.x ∧ D.cappedProjection u = γ := by
  constructor
  · rintro ⟨a, t, h⟩
    obtain ⟨s, rfl⟩ := D.cappedProjectionHom_surjective t
    rw [← map_inv, ← map_mul, ← map_mul] at h
    obtain ⟨z, hz, rfl⟩ := exists_mem_procyclic_map_eq D.cappedProjectionHom D.continuous_cappedProjectionHom h
    refine ⟨z, z.2, ?_, D.cappedProjection_coe z⟩
    obtain ⟨c, r, hr⟩ := D.hCO.1 a.castSucc
    have h1 : (z : D.X.F) ∈ Cyc ((s : D.X.F) * D.y a.castSucc * (s : D.X.F)⁻¹) := by
      have h0 := map_mem_procyclic_map₃ D.U.subtype continuous_subtype_val hz
      rw [map_mul, map_mul, map_inv] at h0
      exact h0
    have h2 : (D.y a.castSucc : D.X.F) ∈ Cyc (r * D.X.x c * r⁻¹) := by
      have := mem_procyclic_self₃ (D.y a.castSucc : D.X.F)
      rw [hr] at this
      exact this.1
    have h3 := cyc_conj_mem (s : D.X.F) h2
    refine ⟨c, s * r, ?_⟩
    rw [show (s : D.X.F) * r * D.X.x c * ((s : D.X.F) * r)⁻¹ = s * (r * D.X.x c * r⁻¹) * (s : D.X.F)⁻¹ by group]
    exact procyclic_le_of_isClosed₂ (cyc_closed _) h3 h1
  · rintro ⟨u, hu, ⟨c, t, h⟩, rfl⟩
    obtain ⟨e, v, hv, hev⟩ := D.hCO.2 c t
    have h1 : u ∈ Cyc (D.U.subtype (⟨v, hv⟩ * D.y e * ⟨v, hv⟩⁻¹)) := by
      show u ∈ Cyc (v * D.y e * v⁻¹)
      rw [← hev]
      exact ⟨h, hu⟩
    obtain ⟨z, hz, rfl⟩ := exists_mem_procyclic_map_eq D.U.subtype continuous_subtype_val h1
    have h2 := map_mem_procyclic_map₃ D.cappedProjectionHom D.continuous_cappedProjectionHom hz
    rw [map_mul, map_mul, map_inv] at h2
    have h3 : D.cappedProjection (D.U.subtype z) = D.cappedProjectionHom z := D.cappedProjection_coe z
    rw [h3]
    by_cases he : e ∈ Set.range (Fin.castSucc : Fin D.m → Fin (D.m + 1))
    · obtain ⟨a, rfl⟩ := he
      exact ⟨a, _, h2⟩
    · rw [D.gm_hkill e he, mul_one, mul_inv_cancel] at h2
      exact ⟨D.e1, 1, procyclic_le_of_isClosed₂ (cyc_closed _) (Subgroup.one_mem _) h2⟩

end GmDat
end
end AbsoluteGrothendieck.CrossedProductTowers.GM
