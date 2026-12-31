import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.CuspValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CappedGroup.HomomorphismExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.RetractSubgroups

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [TotallyDisconnectedSpace K]

theorem tw_up {D : Subgroup K} {V : Subgroup D} {l : D → ℤ_[p]} (hl : IsHom p V l) :
    ∃ L : K → ℤ_[p], IsHom p (V.map D.subtype) L ∧ ∀ d : D, L d = l d := by
  classical
  have e : ∀ d : D, (fun z : K => if h : z ∈ D then l ⟨z, h⟩ else 0) d = l d := fun d => dif_pos d.2
  have hD : ∀ z : V.map D.subtype, (z : K) ∈ D := fun ⟨_, d, _, k⟩ => k ▸ d.2
  refine ⟨fun z : K => if h : z ∈ D then l ⟨z, h⟩ else 0, ⟨?_, ?_⟩, e⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun z : V.map D.subtype => l ⟨z, hD z⟩ :=
      hl.1.comp_continuous (continuous_subtype_val.subtype_mk hD) fun ⟨_, d, hd, k⟩ => by
        subst k
        exact hd
    exact this.congr fun z => (e ⟨z, hD z⟩).symm
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (e (a * b)).trans ((hl.2 a ha b hb).trans (by rw [← e a, ← e b]; rfl))

theorem tw_ext (hp : p ≠ 2) (hP : ProP p K) (hS : Surf p (⊤ : Subgroup K)) {D : Subgroup K}
    (hD : IsClosed (D : Set K)) {g n : ℕ} {α β : Fin g → D} {x : Fin n → D} (hM : MarkSys p α β x)
    {c : Fin n} {s y : D} (hy : Cyc (y : K) = Cyc ((s * x c * s⁻¹ : D) : K)) :
    ∃ (U : Subgroup K) (d : D) (m : ℕ), IsOpen (U : Set K) ∧ (y : K) ^ m ∈ U ∧ (d * y * (d : K)⁻¹) ^ m ∈ U ∧
      ∀ r0 r1 : ℤ_[p], ∃ L : K → ℤ_[p], IsHom p U L ∧ L (y ^ m) = r0 ∧ L ((d * y * (d : K)⁻¹) ^ m) = r1 := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have hPD := ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP D
  have hy' : Cyc y = Cyc (s * x c * s⁻¹) := le_antisymm
    (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ D hD (hy ▸ grp_self (y : K))))
    (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ D hD (hy ▸ grp_self ((s * x c * s⁻¹ : D) : K))))
  obtain ⟨V, d, m, hV, h0, h1, hl⟩ := tw_vals hp hPD hM hy'
  have hG : IsClosed ((V.map D.subtype : Subgroup K) : Set K) := by
    rw [Subgroup.coe_map]
    exact ((V.isClosed_of_isOpen hV).isCompact.image continuous_subtype_val).isClosed
  obtain ⟨U, hU, hle, -, hext⟩ := ClosedSurfaceGroups.CappedGroupWeights₂.homExtendsToOpenSubgroup_holds p K hP hS (V.map D.subtype) ⊤ hG (by simp) le_top
    (ProPTreeDecomposition.VertexGroupAction.finiteDimensional_modPHom_map_of_freeP p V (OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p D hPD (CurveSurfaceGroup.freeP_of_markSys hM) V hV))
  have k0 : (y : K) ^ m ∈ V.map D.subtype := ⟨_, h0, rfl⟩
  have k1 : (d * y * (d : K)⁻¹) ^ m ∈ V.map D.subtype := ⟨_, h1, rfl⟩
  refine ⟨U, d, m, hU, hle k0, hle k1, fun r0 r1 => ?_⟩
  obtain ⟨l, a1, a2, a3⟩ := hl r0 r1
  obtain ⟨l', b1, b2⟩ := tw_up a1
  obtain ⟨L, c1, c2⟩ := hext l' b1
  exact ⟨L, c1, (c2 _ k0).trans ((b2 (y ^ m)).trans a2), (c2 _ k1).trans ((b2 ((d * y * d⁻¹) ^ m)).trans a3)⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
