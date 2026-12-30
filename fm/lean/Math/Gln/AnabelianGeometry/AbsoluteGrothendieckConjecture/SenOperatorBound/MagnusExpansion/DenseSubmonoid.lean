import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.FreeBasisDense
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem inv_mem_closure_submonoid_of_proP {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hF : ProP p F) (M : Submonoid F) (x : F) (hx : x ∈ M) :
    x⁻¹ ∈ closure (M : Set F) := by
  rw [mem_closure_iff]
  intro o ho hxo
  have hU : IsOpen ((fun w => x⁻¹ * w) ⁻¹' o) := ho.preimage (continuous_const_mul _)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simp only [Set.mem_preimage, mul_one]; exact hxo)
  set N' : Subgroup F := N.toOpenSubgroup.toSubgroup with hN'
  have : N'.Normal := N.isNormal'
  have hNo : IsOpen (N' : Set F) := N.toOpenSubgroup.isOpen'
  obtain ⟨n, hn⟩ := hF N' hNo inferInstance
  have hk : x ^ N'.index ∈ N' := Subgroup.pow_index_mem N' x
  have hpos : 0 < N'.index := by rw [hn]; exact pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨k, hk1⟩ : ∃ k, N'.index = k + 1 := ⟨N'.index - 1, by omega⟩
  rw [hk1, pow_succ'] at hk
  have h2 : x⁻¹ * (x * x ^ k) ∈ o := hN hk
  rw [inv_mul_cancel_left] at h2
  exact ⟨x ^ k, h2, M.pow_mem hx k⟩

theorem dense_submonoid_closure_freeProPBasis {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {R : ℕ} (b : Fin R → (⊤ : Subgroup F))
    (hF : ProP p F) (hb : IsFreeProPBasis p ⊤ R b) :
    Dense ((Submonoid.closure (Set.range fun i => (b i : F)) : Submonoid F) : Set F) := by
  set M : Submonoid F := Submonoid.closure (Set.range fun i => (b i : F)) with hM
  let S : Subgroup F :=
    { carrier := closure (M : Set F)
      mul_mem' := fun {x y} hx hy => M.topologicalClosure.mul_mem hx hy
      one_mem' := subset_closure M.one_mem
      inv_mem' := fun {x} hx => by
        have h1 : x⁻¹ ∈ closure ((M : Set F)⁻¹) := by
          rw [← inv_closure]; simpa using hx
        exact closure_minimal (fun y hy => by simpa using inv_mem_closure_submonoid_of_proP p hF M y⁻¹ hy)
          isClosed_closure h1 }
  let K : Subgroup (⊤ : Subgroup F) := S.comap (⊤ : Subgroup F).subtype
  have hK : IsClosed (K : Set (⊤ : Subgroup F)) :=
    (isClosed_closure (s := (M : Set F))).preimage continuous_subtype_val
  have hgK : ∀ i, b i ∈ K := fun i =>
    subset_closure (Submonoid.subset_closure ⟨i, rfl⟩)
  have hV : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ
  intro v
  exact AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.mem_of_isClosed_of_isFreeProPBasis p hF hV hb K hK hgK ⟨v, Subgroup.mem_top v⟩

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
