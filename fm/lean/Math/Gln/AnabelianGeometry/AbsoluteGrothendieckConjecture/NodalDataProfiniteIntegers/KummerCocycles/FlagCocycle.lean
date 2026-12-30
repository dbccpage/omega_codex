import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfinitePowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.DecompositionImage

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

theorem affineMarkedExtension_of_hyperbolic (hH : MarkedSurfaceExtensionHypotheses p π α β x) : IsAffineMarkedExtension p π α β x :=
  ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1⟩

theorem vertexGroup_compact_of_affineMarked (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G) (v : Fin (G.r + 1)) : CompactSpace (G.D v) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact isCompact_iff_compactSpace.1 (hG.1.1 v).1.isCompact

theorem vertexStabilizer_compact_of_affineMarked (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G)
    (v : Fin (G.r + 1)) : CompactSpace (VertexStabiliser₂ G v) :=
  isCompact_iff_compactSpace.1 ((hS hp Γ E π g n α β x k G hH hG).2.2.2.2.2.2.1 v).1.isCompact

theorem mem_procyclic_flag_iff_of_affineMarked (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G) {v : Fin (G.r + 1)} (b : FlagAtVertex G v) (d : G.D v) :
    d ∈ Cyc (yAt G v b) ↔ (d : π.ker) ∈ Cyc (G.y b.1) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact ⟨fun h => grp_map_mem (G.D v).subtype continuous_subtype_val (x := yAt G v b) h,
    fun h => ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ (G.D v) (hG.1.1 v).1 (a := d) (b := yAt G v b) h⟩

theorem profinitePow_vertexGroup_of_affineMarked (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G) {v : Fin (G.r + 1)} {y w : G.D v} {a : ProfiniteInt₂}
    (hw : PwA (y : π.ker) a w) : PwA y a w := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have := vertexGroup_compact_of_affineMarked hH hG v
  obtain ⟨c, hc⟩ := exists_profinitePow y a
  have h1 : (c : π.ker) = w := profinitePow_unique (profinitePow_map (G.D v).subtype continuous_subtype_val hc) hw
  exact Subtype.ext h1 ▸ hc

theorem flagStabilizer_le_of_affineMarked (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G)
    {v : Fin (G.r + 1)} (b : FlagAtVertex G v) : St G b.1 ≤ VertexStabiliser₂ G v := by
  obtain ⟨b, rfl⟩ := b
  exact ((hS hp Γ E π g n α β x k G hH hG).2.2.2.2.2.2.2.1 b).2.1

theorem mem_vertexGroup_of_affineMarked (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G)
    {v : Fin (G.r + 1)} {a : π.ker} (ha : (a : E) ∈ VertexStabiliser₂ G v) : a ∈ G.D v := by
  have h1 : (a : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := Subgroup.mem_inf.2 ⟨ha, a.2⟩
  rw [((hS hp Γ E π g n α β x k G hH hG).2.2.2.2.2.2.1 v).2.2] at h1
  obtain ⟨d, hd, e⟩ := h1
  exact (Subtype.ext e : d = a) ▸ hd

theorem flag_kummerCocycle_laws (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G) (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    (hC : IsCurveStabilizerProfinite C ε h) {v : Fin (G.r + 1)} (b : FlagAtVertex G v) :
    (∃ s : (C v).M, (C v).Par b s) ∧
    (∃! O : ValuationSubring (Fx (C v).π), (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O) ∧
    ∀ O : ValuationSubring (Fx (C v).π), (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O →
      (∀ e : VertexStabiliser₂ G v, (C v).KeepsValuationSubring O e ↔ (e : E) ∈ St G b.1) ∧
      ∀ s : (C v).M, (C v).Par b s → (∃ κ : VertexStabiliser₂ G v → ProfiniteInt₂, IsKummerCocycleAt (C v) ε O s κ) ∧
        ∀ κ : VertexStabiliser₂ G v → ProfiniteInt₂, IsKummerCocycleAt (C v) ε O s κ → ContinuousOn κ {e : VertexStabiliser₂ G v | (C v).KeepsValuationSubring O e} ∧
        (∀ e e' : VertexStabiliser₂ G v, (C v).KeepsValuationSubring O e → (C v).KeepsValuationSubring O e' → κ (e * e') = κ e + chF π e * κ e') ∧
        (∀ (a : ProfiniteInt₂) (w : G.D v), PwA (yAt G v b) a w → h v * κ (inc G v w) = a) ∧
        ∀ (s' : (C v).M) (κ' : VertexStabiliser₂ G v → ProfiniteInt₂) (ρ : ℕ+ → Qb p), (C v).Par b s' → IsKummerCocycleAt (C v) ε O s' κ' →
          ((C v).b b).1.valuation (s' / s - algebraMap (Qb p) (C v).M (ρ 1)) < 1 →
          (∀ m m' : ℕ+, ρ (m * m') ^ (m' : ℕ) = ρ m) → ∃ a : ProfiniteInt₂, ∀ e : VertexStabiliser₂ G v, (C v).KeepsValuationSubring O e → ∀ m : ℕ+,
            (π e : padicAbsGaloisGroup p) (ρ m) =
              ε m ^ ex (κ' e - κ e - (chF π e - 1) * a) m * ρ m := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have := vertexGroup_compact_of_affineMarked hH hG v
  have := vertexStabilizer_compact_of_affineMarked hS hp hH hG v
  have hR := (hS hp Γ E π g n α β x k G hH hG).1
  have hι : (inc G v).range = (prj π (VertexStabiliser₂ G v)).ker := by
    ext a
    constructor
    · rintro ⟨d, rfl⟩
      exact congrArg Subtype.val (d.1.2 : π _ = 1)
    · intro ha
      exact ⟨⟨⟨a, Subtype.ext ha⟩, mem_vertexGroup_of_affineMarked hS hp hH hG a.2⟩, Subtype.ext rfl⟩
  obtain ⟨h1, h2, h3⟩ := hK _ _ _ (C v) ε _ _ _ (h v) _ b (hC v) hε hι
    (fun u u' w a1 a2 => hR.2.2.2.2.2 b.1 u u' w (profinitePow_map (G.D v).subtype continuous_subtype_val a1)
      (profinitePow_map (G.D v).subtype continuous_subtype_val a2)) fun d hd => by
      have q1 := (mem_procyclic_flag_iff_of_affineMarked hH hG b _).1 ((ProPCurveIsomorphisms.PlaceStabilisers.mem_cyc_conj_iff₄ _ _ _).1 (hd.symm ▸ grp_self (yAt G v b)))
      refine (mem_procyclic_flag_iff_of_affineMarked hH hG b d).2 (hR.2.2.2.2.1 b.1 b.1 1 rfl one_pos d (b.2.symm ▸ d.2) ?_).2
      rw [pow_one]
      exact q1
  refine ⟨h1, h2, fun O hO => ⟨fun e => ((h3 O hO).1 e).trans ?_, (h3 O hO).2⟩⟩
  have key : ∀ a : VertexStabiliser₂ G v, a ∈ (Cyc (yAt G v b)).map (inc G v) ↔
      (a : E) ∈ (Cyc (G.y b.1)).map π.ker.subtype := fun a =>
    ⟨fun ⟨d, hd, e1⟩ => ⟨d, (mem_procyclic_flag_iff_of_affineMarked hH hG b d).1 hd, congrArg Subtype.val e1⟩, fun ⟨d, hd, e1⟩ =>
      have h4 : d ∈ G.D v := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (yAt G v b).2)
        (hG.1.1 v).1 hd
      ⟨⟨d, h4⟩, (mem_procyclic_flag_iff_of_affineMarked hH hG b _).2 hd, Subtype.ext e1⟩⟩
  have hle : ∀ a ∈ (Cyc (G.y b.1)).map π.ker.subtype, a ∈ VertexStabiliser₂ G v := by
    rintro _ ⟨d, hd, rfl⟩
    exact (inc G v ⟨d, Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (yAt G v b).2)
        (hG.1.1 v).1 hd⟩).2
  unfold St ExtensionNormaliser
  rw [Subgroup.mem_inf, and_iff_right (Subgroup.mem_inf.1 e.2).1, Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  simp only [SetLike.mem_coe, key]
  refine ⟨fun h5 a => ⟨fun ha => (h5 ⟨a, hle a ha⟩).1 ha, fun ha => ?_⟩, fun h5 a => h5 a⟩
  have h6 : a ∈ VertexStabiliser₂ G v := by
    have := (VertexStabiliser₂ G v).mul_mem ((VertexStabiliser₂ G v).mul_mem ((VertexStabiliser₂ G v).inv_mem e.2) (hle _ ha)) e.2
    rwa [show (e : E)⁻¹ * (e * a * (e : E)⁻¹) * e = a by group] at this
  exact (h5 ⟨a, h6⟩).2 ha

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
