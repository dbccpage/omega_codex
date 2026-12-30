import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexCurve.ExtensionCurve

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexCurve₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (procyclic_map_of_continuous self_mem_procyclic)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.CrossedProductTowers.CP

variable {p : ℕ} [Fact p.Prime]

theorem isOpen_range_proj_of_map_eq {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] {π : E →* Γ} (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hs : Function.Surjective π) {A B : Subgroup E} (hB : IsOpen (B : Set E)) (h : A.map π = B.map π) :
    IsOpen ((prj π A).range : Set (padicAbsGaloisGroup p)) := by
  have e1 : ((prj π A).range : Set (padicAbsGaloisGroup p)) = Subtype.val '' (B.map π : Set Γ) := by
    rw [← h]
    ext s
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ⟨a, a.2, rfl⟩, ha⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  rw [e1]
  refine hΓ.isOpenMap_subtype_val _ ?_
  have : B.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ hB
    exact Subgroup.finiteIndex_of_finite_quotient
  have : (B.map π).FiniteIndex :=
    ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := B)
      (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd _ hs))⟩
  refine Subgroup.isOpen_of_isClosed_of_finiteIndex (G := Γ) (B.map π) ?_
  rw [Subgroup.coe_map]
  exact ((Subgroup.isClosed_of_isOpen _ hB).isCompact.image hπ).isClosed

theorem vertexCurve_of_surfaceGroupLocal (hL : Lift_Cut) (hE : E1_Cut p) (hEnd : ProfiniteSurfaceGroupLocal.End_Cut p) (hFull : ProfiniteSurfaceGroupLocal.Full_Cut p) (hFr : ProfiniteSurfaceGroupLocal.Fr_Cut)
    (hPerf : ProfiniteSurfaceGroupLocal.PerfectnessStatement) : Vtx_Cut p := by
  intro Γ E _ _ _ _ _ _ π k n G x v KK _ _ ac y hΓ hπ hs hA h1 hR hPm hS hO hT hM hy
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  obtain ⟨hop, -, hv, hb⟩ := hE Γ E π k n G hπ (fun w => ⟨(hA.1 w).1, h1 w⟩) hR hPm
  obtain ⟨v1, v2, v3⟩ := hv v
  obtain ⟨a1, a2, a3, a4⟩ := hA.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 a1.isCompact
  have : CompactSpace (VertexStabiliser₂ G v) := isCompact_iff_compactSpace.1 v1.isCompact
  have hle : VertexStabiliser₂ G v ≤ ExtensionNormaliser π (G.D v) := inf_le_right
  have hcy : ∀ (c : Fin (G.nv v)) (w : G.D v), w ∈ Cyc (G.z v c) ↔ (w : π.ker) ∈ Cyc (G.y (G.ev v c).1) :=
    fun c w => by
      let q := Pi.evalMonoidHom (fun _ : Fin (G.nv v) => G.D v) c
      have e : Cyc (G.z v c) = Cyc (yG G v c) := le_antisymm
        (grp_le_of_mem (grp_map_mem q (continuous_apply c) (a4.ge (self_mem_procyclic _))))
        (grp_le_of_mem (grp_map_mem q (continuous_apply c) (a4.le (self_mem_procyclic _))))
      rw [e, ← Subgroup.mem_map_iff_mem (G.D v).subtype_injective, procyclic_map_of_continuous _ continuous_subtype_val]
      rfl
  refine isQuotE_of_malnormal_of_conj_procyclic (pr := prV G v) (ι := inc G v) (y := y) (ac := ac.comp (Subgroup.inclusion hle)) hL hEnd hFull hFr hPerf (isOpen_range_proj_of_map_eq hΓ hπ hs hop v2)
    ((continuous_subtype_val.comp (hπ.comp continuous_subtype_val)).subtype_mk _)
    (prj π (VertexStabiliser₂ G v)).rangeRestrict_surjective ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : VertexStabiliser₂ G v => (t : E)) h))) (fun e => ⟨fun he => ?_, ?_⟩)
    (h1 v) a2 a3 (fun e c => ?_) (fun e => hS (Subgroup.inclusion hle e))
    (fun w => (hO w).preimage (continuous_subtype_val.subtype_mk _ : Continuous (Subgroup.inclusion hle))) hT hM hy a4
  · have h2 := congrArg Subtype.val he
    have h3 : (e : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := ⟨e.2, Subtype.ext h2⟩
    rw [v3] at h3
    obtain ⟨d, hd, e1⟩ := h3
    exact ⟨⟨d, hd⟩, Subtype.ext e1⟩
  · rintro ⟨d, rfl⟩
    have h2 := congrArg Subtype.val (MonoidHom.mem_ker.1 d.1.2)
    exact Subtype.ext h2
  · have h4 := hb (G.ev v c).1 e
    rw [(G.ev v c).2] at h4
    obtain ⟨d, hd, h5⟩ := h4 e.2
    refine ⟨⟨d, hd⟩, fun w w' h6 => ?_⟩
    have h7 : (w' : π.ker) = MulAut.conjNormal (e : E) (w : π.ker) :=
      Subtype.ext (congrArg (fun t : VertexStabiliser₂ G v => (t : E)) h6)
    rw [mem_cyc_conj_iff_conj_mem_cyc, hcy, hcy, h5 w, ← h7]
    rfl

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexCurve₂
