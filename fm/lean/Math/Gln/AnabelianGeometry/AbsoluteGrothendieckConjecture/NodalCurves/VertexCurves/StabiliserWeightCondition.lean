import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.StabiliserExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.OpenNormaliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.RetractSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.OpenSubgroupClasses.OpenRetract
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.ActionAndMarking

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

theorem we_vertexStabilizerProj₂ (hH : Hyp p π α β x) (hG : G.Good p x g) (v : Fin (G.r + 1))
    (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) [CompactSpace (VertexStabiliser₂ G v)] :
    CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (vertexStabilizerProj G v) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨-, -, -, hP, hMS, -, hWE⟩ := hH
  obtain ⟨hcl, hMv, -⟩ := hG.1.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hcl.isCompact
  intro V hV φ hφ
  let j0 : (vertexStabilizerProj G v).ker →* π.ker := (G.D v).subtype.comp (vertexGroupEquivKer hv).symm.toMonoidHom
  have hj0 : Continuous j0 := continuous_subtype_val.comp (vertexGroupEquivKer_symm_cont hv)
  let Vd : Subgroup (G.D v) := V.comap (vertexGroupEquivKer hv).toMonoidHom
  have hVdo : IsOpen (Vd : Set (G.D v)) := hV.preimage (vertexGroupEquivKer_cont hv)
  have hVc : IsClosed ((Vd.map (G.D v).subtype : Subgroup π.ker) : Set π.ker) := by
    rw [Subgroup.coe_map]
    exact ((Vd.isClosed_of_isOpen hVdo).isCompact.image continuous_subtype_val).isClosed
  have hfd := ProPTreeDecomposition.VertexGroupAction.finiteDimensional_modPHom_map_of_freeP p Vd (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p (G.D v) (ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP _)
    (CrossedProductExtension.InertiaSection.freeP_top_of_markSys p hMv) Vd hVdo)
  obtain ⟨U, hVU, r, hUo, -, hr, hr1⟩ :=
    ProPTreeDecomposition.FreeSystemCharacters.finiteRankClosedSubgroupRetract_holds p π.ker hP (CrossedProductExtension.InertiaSection.freeP_top_of_markSys p hMS) _ ⊤ hVc isOpen_univ le_top hfd
  let φd : Vd → ℂ_[p] := fun w => φ ⟨vertexGroupEquivKer hv w, w.2⟩
  have hφd : isContinuousHomToCp p Vd φd :=
    ⟨hφ.1.comp (((vertexGroupEquivKer_cont hv).comp continuous_subtype_val).subtype_mk _), fun a b =>
      hφ.2 ⟨vertexGroupEquivKer hv a, a.2⟩ ⟨vertexGroupEquivKer hv b, b.2⟩⟩
  have hd := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isHom_comp_ofMapSubtype p Vd hφd
  let φ'' : U → ℂ_[p] := fun u => φd (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.ofMapSubtype Vd (r u))
  have hφ'' : isContinuousHomToCp p U φ'' :=
    ⟨hd.1.comp hr, fun u w => by simp only [φ'', map_mul]; exact hd.2 _ _⟩
  have hsp := hWE U hUo φ'' hφ''
  have hmemV' : ∀ u : (vertexStabilizerProj G v).ker, u ∈ V → j0 u ∈ Vd.map (G.D v).subtype := fun u hu =>
    ⟨(vertexGroupEquivKer hv).symm u, by
      show vertexGroupEquivKer hv ((vertexGroupEquivKer hv).symm u) ∈ V
      rw [MulEquiv.apply_symm_apply]
      exact hu, rfl⟩
  let f : V → U := fun u => ⟨j0 u, hVU (hmemV' u u.2)⟩
  have hf : Continuous f := (hj0.comp continuous_subtype_val).subtype_mk _
  have hφeq : φ = LinearMap.funLeft ℂ_[p] ℂ_[p] f φ'' := by
    funext u
    show φ u = φd (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.ofMapSubtype Vd (r (f u)))
    have e1 : r (f u) = ⟨j0 u, hmemV' u u.2⟩ := hr1 ⟨j0 u, hmemV' u u.2⟩
    rw [e1]
    show φ u = φ ⟨vertexGroupEquivKer hv _, _⟩
    congr 1
  rw [hφeq]
  have h2 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] f) hsp
  rw [Submodule.map_span] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨ψ, ⟨hψ, k, UE, hk, hUEo, hUE⟩, rfl⟩
  obtain ⟨N, hNo, hN⟩ := exists_open_subgroup_normalising (vertexStabilizerProj G v).ker V hV
  refine ⟨⟨hψ.1.comp hf, fun a b => ?_⟩, k, UE.comap (VertexStabiliser₂ G v).subtype ⊓ N, hk, ?_, ?_⟩
  · show ψ (f (a * b)) = ψ (f a) + ψ (f b)
    rw [← hψ.2]
    rfl
  · rw [Subgroup.coe_inf]
    exact (hUEo.preimage continuous_subtype_val).inter hNo
  · intro e he u y hy
    have hyV := hN e he.2 u u.2 y hy
    obtain ⟨hyU, heq⟩ := hUE (e : E) he.1 (f u) (j0 y) (by
      show ((y : VertexStabiliser₂ G v) : E) = (e : E) * (((u : (vertexStabilizerProj G v).ker) : VertexStabiliser₂ G v) : E) * (e : E)⁻¹
      rw [hy]
      rfl)
    exact ⟨hyV, heq⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
