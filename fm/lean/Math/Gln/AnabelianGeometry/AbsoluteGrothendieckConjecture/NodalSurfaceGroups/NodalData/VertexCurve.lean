import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexCurve

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0}

theorem compactSpace_vertexGroup (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (v : Fin (G.r + 1)) : CompactSpace (G.D v) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact isCompact_iff_compactSpace.1 (hG.1.1 v).1.isCompact

theorem compactSpace_vertexStabiliser (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c)
    (v : Fin (G.r + 1)) : CompactSpace (VertexStabiliser₂ G v) :=
  isCompact_iff_compactSpace.1 ((hS hp Γ E π g α β k G hH hG hN).2.2.2.2.2.1 v).1.isCompact

theorem curveHypotheses_vertexStabiliser (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c)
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

theorem as_cyc_D (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) {v : Fin (G.r + 1)} (b : FlagAtVertex G v) (d : G.D v) :
    d ∈ Cyc (yAt G v b) ↔ (d : π.ker) ∈ Cyc (G.y b.1) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact ⟨fun h => grp_map_mem (G.D v).subtype continuous_subtype_val (x := yAt G v b) h,
    fun h => ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ (G.D v) (hG.1.1 v).1 (a := d) (b := yAt G v b) h⟩

theorem flag_kummer_cocycle (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) {ε : ℕ → Qb p} (hε : CurveSurfaceGroup.Eps p ε) {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
    (hC : HasCurveVertexStabilisers C ε h) {v : Fin (G.r + 1)} (b : FlagAtVertex G v) :
    (∃ s : (C v).M, (C v).Par b s) ∧
    (∃! O : ValuationSubring (Fx (C v).π), (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O) ∧
    ∀ O : ValuationSubring (Fx (C v).π), (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O →
      (∀ e : VertexStabiliser₂ G v, (C v).KeepsValuationSubring O e ↔ (e : E) ∈ St G b.1) ∧
      ∀ s : (C v).M, (C v).Par b s → (∃ κ : VertexStabiliser₂ G v → ℤ_[p], (C v).Kap ε O s κ) ∧
        ∀ κ : VertexStabiliser₂ G v → ℤ_[p], (C v).Kap ε O s κ → ContinuousOn κ {e : VertexStabiliser₂ G v | (C v).KeepsValuationSubring O e} ∧
        (∀ e e' : VertexStabiliser₂ G v, (C v).KeepsValuationSubring O e → (C v).KeepsValuationSubring O e' → κ (e * e') = κ e + chE π e * κ e') ∧
        (∀ (a : ℤ_[p]) (w : G.D v), IsPadicPower₄ p (yAt G v b) a w → h v * κ (inc G v w) = a) ∧
        ∀ (s' : (C v).M) (κ' : VertexStabiliser₂ G v → ℤ_[p]) (ρ : ℕ → Qb p), (C v).Par b s' → (C v).Kap ε O s' κ' →
          ((C v).b b).1.valuation (s' / s - algebraMap (Qb p) (C v).M (ρ 0)) < 1 →
          (∀ m : ℕ, ρ (m + 1) ^ p = ρ m) → ∃ a : ℤ_[p], ∀ e : VertexStabiliser₂ G v, (C v).KeepsValuationSubring O e → ∀ m : ℕ,
            (π e : padicAbsGaloisGroup p) (ρ m) =
              ε m ^ (PadicInt.toZModPow m (κ' e - κ e - (chE π e - 1) * a)).val * ρ m := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have := compactSpace_vertexGroup hH hG v
  have := compactSpace_vertexStabiliser hS hp hH hG hN v
  have hV := curveHypotheses_vertexStabiliser hS hp hH hG hN v
  have hmax := ((hS hp Γ E π g α β k G hH hG hN).2.2.2.2.2.2.1 b.1).2.2.2.2.1
  have hm : MaxCyc (yAt G v b) := ⟨fun h1 => hmax.1 (congrArg Subtype.val h1), fun c hc =>
    grp_le_of_mem ((as_cyc_D hH hG b c).2 (hmax.2 c (grp_le_of_mem
      (grp_map_mem (G.D v).subtype continuous_subtype_val (hc (grp_self _)))) (grp_self _)))⟩
  obtain ⟨h1, h2, h3⟩ := hK _ _ _ (C v) ε _ _ _ (h v) _ b (hC v) hε hV.2.2.2.2.1 hm fun d hd =>
    MarkedGraphOfGroups.as_norm hV.2.2.2.2.2.1 (hG.1.1 v).2.1 hm (hd ▸ grp_self _)
  refine ⟨h1, h2, fun O hO => ⟨fun e => ((h3 O hO).1 e).trans ?_, (h3 O hO).2⟩⟩
  have key : ∀ a : VertexStabiliser₂ G v, a ∈ (Cyc (yAt G v b)).map (inc G v) ↔
      (a : E) ∈ (Cyc (G.y b.1)).map π.ker.subtype := fun a =>
    ⟨fun ⟨d, hd, e1⟩ => ⟨d, (as_cyc_D hH hG b d).1 hd, congrArg Subtype.val e1⟩, fun ⟨d, hd, e1⟩ =>
      have h4 : d ∈ G.D v := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (yAt G v b).2)
        (hG.1.1 v).1 hd
      ⟨⟨d, h4⟩, (as_cyc_D hH hG b _).2 hd, Subtype.ext e1⟩⟩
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
end AbsoluteGrothendieck.NodalSurfaceGroup
