import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.VertexCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0}

theorem compactSpace_vertexStabiliser_atEveryPrime (hS : VertexAndFlagStabilisersAtEveryPrime p) (hp : 2 ≤ p) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c)
    (v : Fin (G.r + 1)) : CompactSpace (VertexStabiliser₂ G v) :=
  isCompact_iff_compactSpace.1 ((hS hp Γ E π g α β k G hH hG hN).2.2.2.2.2.1 v).1.isCompact

theorem curveHypotheses_vertexStabiliser_atEveryPrime (hS : VertexAndFlagStabilisersAtEveryPrime p) (hp : 2 ≤ p) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c)
    (v : Fin (G.r + 1)) : CvH p (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (G.gv v) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨-, -, hop, -, -, hv, -⟩ := hS hp Γ E π g α β k G hH hG hN
  obtain ⟨-, h1, h2⟩ := hv v
  obtain ⟨hcl, hM, hz⟩ := hG.1.1 v
  refine ⟨as_inc_cont v, fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : VertexStabiliser₂ G v => (t : E)) h)),
    continuous_subtype_val.comp (hH.2.1.comp continuous_subtype_val), ?_, ?_,
    ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hH.2.2.2.1 _, _, _, _, _, G.ev v, hM, fun j => ?_⟩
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
        (Nat.eq_zero_of_zero_dvd (by have q := Subgroup.index_map_dvd (E1 G) hH.2.2.1; rwa [h] at q))⟩
    refine Subgroup.isOpen_of_isClosed_of_finiteIndex (G := Γ) ((E1 G).map π) ?_
    rw [Subgroup.coe_map]
    exact ((Subgroup.isClosed_of_isOpen _ hop).isCompact.image hH.2.1).isClosed
  · ext a
    constructor
    · rintro ⟨d, rfl⟩
      exact congrArg Subtype.val (d.1.2 : π _ = 1)
    · intro ha
      have h3 : (a : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := ⟨a.2, Subtype.ext ha⟩
      rw [h2] at h3
      obtain ⟨d, hd, e1⟩ := h3
      exact ⟨⟨d, hd⟩, Subtype.ext e1⟩
  · obtain ⟨d, hd, e1⟩ := hz j
    exact ⟨⟨d, hd⟩, le_antisymm (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hcl (e1 ▸ grp_self _)))
      (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hcl (e1.symm ▸ grp_self _)))⟩

end

end AbsoluteGrothendieck.NodalSurfaceGroup
