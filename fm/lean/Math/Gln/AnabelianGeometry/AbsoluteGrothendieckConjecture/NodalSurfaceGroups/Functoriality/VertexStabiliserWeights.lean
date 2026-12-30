import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.HomomorphismExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.StabiliserWeightCondition

namespace AbsoluteGrothendieck.NodalSurfaceGroup.Fn
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ}
  {α β : Fin g → (⊤ : Subgroup π.ker)} {G : CuspidalGraphOfGroups π.ker k 0}

theorem weightCondition_vertexStabilizer (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (v : Fin (G.r + 1))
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
  let φd : Vd → ℂ_[p] := fun w => φ ⟨vertexGroupEquivKer hv w, w.2⟩
  have hφd : isContinuousHomToCp p Vd φd :=
    ⟨hφ.1.comp (((vertexGroupEquivKer_cont hv).comp continuous_subtype_val).subtype_mk _), fun a b =>
      hφ.2 ⟨vertexGroupEquivKer hv a, a.2⟩ ⟨vertexGroupEquivKer hv b, b.2⟩⟩
  obtain ⟨U, φ'', hle, hUo, hφ'', hr⟩ := fn_ext hP ⟨_, _, _, hMS⟩ hcl (CrossedProductExtension.InertiaSection.freeP_top_of_markSys p hMv) Vd hVdo φd hφd
  have hsp := hWE U hUo φ'' hφ''
  have hmemV' : ∀ u : V, (vertexGroupEquivKer hv).symm u ∈ Vd := fun u => by
    show vertexGroupEquivKer hv ((vertexGroupEquivKer hv).symm u) ∈ V
    rw [MulEquiv.apply_symm_apply]
    exact u.2
  let f : V → U := fun u => ⟨j0 u, hle ⟨_, hmemV' u⟩⟩
  have hf : Continuous f := (hj0.comp continuous_subtype_val).subtype_mk _
  have hφeq : φ = LinearMap.funLeft ℂ_[p] ℂ_[p] f φ'' := by
    funext u
    refine Eq.trans ?_ (hr ⟨_, hmemV' u⟩).symm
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
end AbsoluteGrothendieck.NodalSurfaceGroup.Fn
