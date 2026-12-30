import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CurveIsomorphisms.CurveGroupDescriptions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexIsomorphisms

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
open AbsoluteGrothendieck.MarkedGraphOfGroups (as_inc_cont as_inc_val as_res as_res_val as_prj as_NE_tr)
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

theorem isAffineMarkedExtension_of_hyperbolic (hH : MarkedSurfaceExtensionHypotheses p π α β x) : IsAffineMarkedExtension p π α β x :=
  ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1⟩

theorem compactSpace_vertexGroup_of_affineMarked (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G) (v : Fin (G.r + 1)) : CompactSpace (G.D v) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact isCompact_iff_compactSpace.1 (hG.1.1 v).1.isCompact

theorem compactSpace_vertexStabilizer_of_affineMarked (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G)
    (v : Fin (G.r + 1)) : CompactSpace (VertexStabiliser₂ G v) :=
  isCompact_iff_compactSpace.1 ((hS hp Γ E π g n α β x k G hH hG).2.2.2.2.2.2.1 v).1.isCompact

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem range_vertex_inclusion_eq_ker {v : Fin (G.r + 1)} (h2 : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) :
    (inc G v).range = (prj π (VertexStabiliser₂ G v)).ker := by
  ext a
  constructor
  · rintro ⟨d, rfl⟩
    exact congrArg Subtype.val (d.1.2 : π _ = 1)
  · intro ha
    have h3 : (a : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := ⟨a.2, Subtype.ext ha⟩
    rw [h2] at h3
    obtain ⟨d, hd, e1⟩ := h3
    exact ⟨⟨d, hd⟩, Subtype.ext e1⟩

theorem vertex_isAffineHyperbolicExtension_of_affineMarked (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G)
    (v : Fin (G.r + 1)) : IsAffineHyperbolicExtension (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (G.gv v) := by
  obtain ⟨-, hn, -, hop, -, -, hv, -⟩ := hS hp Γ E π g n α β x k G hH hG
  obtain ⟨-, h1, h2⟩ := hv v
  obtain ⟨hcl, h3, hM, hz⟩ := hG.1.1 v
  refine ⟨as_inc_cont v, fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : VertexStabiliser₂ G v => (t : E)) h)),
    continuous_subtype_val.comp (hH.2.1.comp continuous_subtype_val), ?_, range_vertex_inclusion_eq_ker h2,
    _, _, _, _, G.ev v, hn v, h3, hM, fun j => ⟨1, ?_⟩⟩
  · have e1 : ((prj π (VertexStabiliser₂ G v)).range : Set (padicAbsGaloisGroup p)) = Subtype.val '' ((E1 G).map π : Set Γ) := by
      rw [← h1]
      ext s
      exact ⟨fun ⟨a, ha⟩ => ⟨_, ⟨a, a.2, rfl⟩, ha⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
    rw [e1]
    refine hH.1.isOpenMap_subtype_val _ ?_
    have : (E1 G).FiniteIndex := by
      have := Subgroup.quotient_finite_of_isOpen _ hop
      exact Subgroup.finiteIndex_of_finite_quotient
    have : ((E1 G).map π).FiniteIndex :=
      ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := E1 G)
        (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd _ hH.2.2.1))⟩
    refine Subgroup.isOpen_of_isClosed_of_finiteIndex (G := Γ) ((E1 G).map π) ?_
    rw [Subgroup.coe_map]
    exact ((Subgroup.isClosed_of_isOpen _ hop).isCompact.image hH.2.1).isClosed
  · rw [one_mul, inv_one, mul_one]
    have hev : ∀ {u w : Fin (G.nv v) → G.D v}, u ∈ Cyc w → u j ∈ Cyc (w j) := fun h =>
      grp_map_mem (Pi.evalMonoidHom (fun _ : Fin (G.nv v) => G.D v) j) (continuous_apply j) h
    exact le_antisymm (grp_le_of_mem (hev (w := ProfiniteNodalTheorem.yG G v) (hz ▸ grp_self _)))
      (grp_le_of_mem (hev (u := ProfiniteNodalTheorem.yG G v) (hz ▸ grp_self _)))

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem vertex_isQuotient_of_maximalUnramifiedTower {v : Fin (G.r + 1)} [CompactSpace (G.D v)] [T2Space (G.D v)] [TotallyDisconnectedSpace (G.D v)]
    {C : Cv p (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v)} {ε : ℕ+ → Qb p} {h : ProfiniteInt₂ˣ} {g : ℕ} (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    (h2 : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype)
    (hC : IsMaximalUnramifiedTower C ε (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) h g) :
    IsQuotE p (inc G v) (ProfiniteNodalTheorem.prV G v) (ProfiniteNodalTheorem.yG G v) g True :=
  isQuotient_of_maximalUnramifiedTower (pr := ProfiniteNodalTheorem.prV G v) (G.ev v) hC (MonoidHom.rangeRestrict_surjective _) (fun _ => rfl)
    (fun _ he => range_vertex_inclusion_eq_ker h2 ▸ congrArg Subtype.val he) hε

theorem vertex_curve_theorem : Crv_Cut p := by
  intro hS hp Γ E _ _ _ _ _ _ π g n α β x k G ε hH hG hε
  have key : ∀ v : Fin (G.r + 1), ∃ (C : Cv p (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v)) (h : ProfiniteInt₂ˣ),
      IsMaximalUnramifiedTower C ε (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) h (G.gv v) := fun v => by
    have := compactSpace_vertexGroup_of_affineMarked hH hG v
    exact exists_maximalUnramifiedTower_of_quotient (pr := ProfiniteNodalTheorem.prV G v) (G.ev v) (hG.2.2.2.2.2.2.2.2.2 v)
      (fun _ => rfl) hε
  choose C h hC using key
  exact ⟨C, h, hC⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
