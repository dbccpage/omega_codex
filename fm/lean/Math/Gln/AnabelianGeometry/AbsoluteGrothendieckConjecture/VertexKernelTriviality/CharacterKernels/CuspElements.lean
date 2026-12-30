import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.TorsionCuspInfiniteOrder

namespace AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

theorem cuspElements_of_prime (p : ℕ) [Fact p.Prime] : Leg_Cut p := by
  intro F _ _ _ _ _ _ g n α β x N0 h1 h3 hP
  classical
  obtain ⟨⟨F1, i1, i2, i3, i4, i5, i6, q, hq⟩, ⟨n1, cb, tb0, hL0⟩, H⟩ :=
    openSubgroupProPQuotientType_holds p F g n α β x (N0 : Subgroup F) h1 h3 hP N0.isOpen
  obtain ⟨-, g1, α1, β1, y, u, hL, hI, hM, -⟩ := H F1 q n1 cb tb0 hq hL0
  refine ⟨Finset.univ.image fun b : Fin n1 => cu (N0 : Subgroup F) ((u b : F) * tb0 b) (x (cb b)), ?_, ?_⟩
  · intro t ht
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ht
    have hm := Malnormality.cu_mem_of_isOpen (U := (N0 : Subgroup F)) N0.isOpen ((u b : F) * tb0 b) (x (cb b))
    refine ⟨hm, fun hO => ?_⟩
    have hy : y b ≠ 1 := by simpa using CuspDistribution.kap_pow_ne p hM b 0
    apply hy
    rw [← hI b ⟨_, hm⟩ rfl]
    refine (hq.2.2 _).2 fun V hn ho ha => ?_
    have hle : V.map (N0 : Subgroup F).subtype ≤ N0 := Subgroup.map_subtype_le V
    have hs : (V.map (N0 : Subgroup F).subtype).subgroupOf N0 = V :=
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) V
    have h := hO (V.map (N0 : Subgroup F).subtype) (by
        rw [Subgroup.coe_map]; exact N0.isOpen.isOpenMap_subtype_val _ ho) hle
      ((Subgroup.normal_subgroupOf_iff_le_normalizer hle).1 (by rw [hs]; exact hn))
      (by rw [Subgroup.relIndex, hs]; exact ha)
    rw [← hs]
    exact h
  · intro j f
    obtain ⟨b, ⟨rfl, m, hm, z, hz, rfl⟩, -⟩ := hL j f
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b), m, hm, ?_⟩
    unfold InC cu
    beta_reduce
    generalize (N0 : Subgroup F).relIndex _ = k
    generalize (u b : F) * tb0 b = t
    rw [conj_pow]
    have : (m * t * z)⁻¹ * (m * (t * x (cb b) ^ k * t⁻¹) * m⁻¹) * (m * t * z) = z⁻¹ * x (cb b) ^ k * z := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hz)
      (Subgroup.pow_mem _ (Malnormality.self_mem_procyclic _) k)) hz

end
end AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
