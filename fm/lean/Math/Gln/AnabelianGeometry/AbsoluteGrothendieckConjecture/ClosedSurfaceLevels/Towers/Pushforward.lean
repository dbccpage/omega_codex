import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.TowerDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Towers.SemilinearIsomorphism

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Tw (tw_GT_iff tw_GT_re map_mem_procyclic_iff_mem_sup_ker)
end AbsoluteGrothendieck.ClosedGroupLevels.Tw
namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw.IsMarkedVertexGroup
end AbsoluteGrothendieck.ClosedGroupLevels.Tw.IsMarkedVertexGroup

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
section
variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {KK : Type} [Field KK] [Algebra k KK] {af : D →* RingAut KK}

end

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {n : ℕ}
  {x : Fin n → π.ker}
variable {N V : Subgroup π.ker} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {q : V →* D} {g1 n1 : ℕ} {y : Fin n1 → D}
  {X : Fin n1 → Subgroup π.ker} {EU : Subgroup E} {KK : Type} [Field KK] [Algebra (Qb p) KK]

theorem IsMarkedVertexGroup.ker_eq_subgroupOf (H : IsMarkedVertexGroup x N V q g1 y X EU) : q.ker = (Op p N).subgroupOf V := Subgroup.ext H.ker
theorem IsMarkedVertexGroup.cyc (H : IsMarkedVertexGroup x N V q g1 y X EU) (z d : V) :
    (d : π.ker) ∈ Cyc (z : π.ker) ⊔ Op p N ↔ q d ∈ Cyc (q z) := by
  have := H.cpt
  have h := CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_map V.subtype continuous_subtype_val z
  rw [map_mem_procyclic_iff_mem_sup_ker H.qc, H.ker_eq_subgroupOf, ← Subgroup.mem_map_iff_mem V.subtype_injective, Subgroup.map_sup, ← h,
    Subgroup.subgroupOf_map_subtype, inf_eq_left.2 H.oV]
  rfl

theorem tw_push (H : IsMarkedVertexGroup x N V q g1 y X EU) {a0 : V →* RingAut KK} {g m : ℕ} {z : Fin m → V}
    {Y : Fin m → Subgroup π.ker} (hY : ∀ j : Fin m, Y j ∈ LevelFlags₂ π x N ∧ Y j ≤ V ∧ Y j = Cyc (z j : π.ker) ⊔ Op p N)
    (hL : ∀ W ∈ LevelFlags₂ π x N, W ≤ V → ∃! j : Fin m, ∃ a ∈ V, W = cj a (Y j))
    (hG : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) a0 ((Op p N).subgroupOf V) z g) (hR : HasCharacterRank p (Op p N) V (2 * g + m - 1)) :
    ∃ af : D →* RingAut KK, (∀ u : V, af (q u) = a0 u) ∧ ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1 := by
  have := H.cpt
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p H.pc
  obtain ⟨af, haf⟩ := tw_lift H.qs a0 fun u hu => (hG.2.1 u).2 ((H.ker u).1 hu)
  have e0 : a0 = af.comp q := (MonoidHom.ext haf).symm
  rw [e0, ← H.ker_eq_subgroupOf, tw_GT_iff H.qc H.qs] at hG
  choose τ a ha hτ using fun c : Fin n1 => (hL _ (H.fl c).1 (H.fl c).2.1).exists
  have hb : Function.Bijective τ := by
    refine ⟨fun c c' h => (H.ls _ (H.fl c).1 (H.fl c).2.1).unique ⟨1, V.one_mem, (cj_one_left _).symm⟩
      ⟨a c * (a c')⁻¹, V.mul_mem (ha c) (V.inv_mem (ha c')), ?_⟩, fun j => ?_⟩
    · rw [cj_mul_left, hτ c', cj_inv_cj₂, hτ c, h]
    · obtain ⟨c, ⟨b, hb, h⟩, -⟩ := H.ls _ (hY j).1 (hY j).2.1
      refine ⟨c, (hL _ (hY j).1 (hY j).2.1).unique ⟨b * a c, V.mul_mem hb (ha c), ?_⟩
        ⟨1, V.one_mem, (cj_one_left _).symm⟩⟩
      rw [cj_mul_left, ← hτ, h]
  have hm : n1 = m := by simpa using Fintype.card_of_bijective hb
  obtain ⟨α, β, hM⟩ := H.mr
  have hg : 2 * g + m - 1 = 2 * g1 + n1 - 1 :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le (hR.symm.trans H.rk)
  obtain rfl : g = g1 := by have := hM.1; omega
  refine ⟨af, haf, tw_GT_re hG τ hb.2 fun c => ⟨(q ⟨a c, ha c⟩)⁻¹, Subgroup.ext fun w => ?_⟩⟩
  obtain ⟨u, rfl⟩ := H.qs w
  rw [CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, inv_inv, ← map_mul, ← map_inv, ← map_mul, ← (H.fl c).2.2, hτ c, mem_cj_iff, ← H.cyc,
    ← (hY _).2.2]
  simp [mul_assoc]

end
end AbsoluteGrothendieck.ClosedGroupLevels.Tw
