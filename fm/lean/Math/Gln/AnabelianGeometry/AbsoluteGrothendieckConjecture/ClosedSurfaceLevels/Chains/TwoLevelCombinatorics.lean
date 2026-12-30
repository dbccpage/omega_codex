import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.TwoLevels

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ba
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_eq_Op_iff stabiliserImage_eq_proPResidual_iff stabiliserImage_le Nq_eq_Op_of_Up isClosed_proPResidual₂ conj_mem_proPResidual proPResidual_le₂ proPResidual_le_stabiliserImage proPResidual_le_levelPreimage map_mem_proPResidual cE_Op_comm cE_cj_eq_cj_conjNormal)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cE_coe_eq_cj cE_inf_distrib cE_eq_cE_iff cE_inv_cE cE_cE_inv cE_le_cE_iff conjNormal_mem_cE_iff cE_mul_left cE_one_left isOpen_cE cE_sup_distrib cj_Im_eq_Im_cj_cj)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_of_mem_nz cj_Op_comm cj_Op_of_mem_nz cj_inf_distrib cj_eq_cj_iff cj_inv_cj₂ cj_cj_inv₂ cj_le_cj_iff cj_mul_left cj_nz_comm cj_one_left cj_eq_self_of_mem)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cj_sup_distrib coe_NE continuous_conjNormal_ker₂ mul_mul_inv_mem_conjSubgroup mem_extNormaliser_iff_conj_eq mem_proPResidual_iff mem_proPResidual_iff_map_eq_one mem_cE_iff mem_cj_iff mem_normaliser_iff_conj_eq mem_levelPreimage_iff mem_pre')
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (normaliser_le_normaliser_proPResidual conj_mem_of_mem_normaliser₂ levelPreimage_bot pre_cj_q_eq_cj_pre pre_closed levelPreimage_inf levelPreimage_inj levelPreimage_le_iff pre_leN levelPreimage_mono pre_nz levelPreimage_top)
end AbsoluteGrothendieck.ClosedGroupLevels.Ba
namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch.TwoLevelCombinatorics₂
end AbsoluteGrothendieck.ClosedGroupLevels.Ch.TwoLevelCombinatorics₂
namespace AbsoluteGrothendieck.ClosedGroupLevels.Chain
end AbsoluteGrothendieck.ClosedGroupLevels.Chain
namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (F1 G cb cu ed g1 i1 i2 i3 i4 i5 i6)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (k mk n1 pre q tb vt y α1 β1)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

variable (π x N N') in
structure TwoLevelCombinatorics₂ : Prop where
  le : N' ≤ N
  nn : N ≤ nz N'
  tV : ∀ u ∈ N, ∀ V ∈ LevelVertices₂ π x N', cj u V ∈ LevelVertices₂ π x N'
  tE : ∀ u ∈ N, ∀ V ∈ LevelEdges₂ π x N', cj u V ∈ LevelEdges₂ π x N'
  tC : ∀ u ∈ N, ∀ V ∈ LevelCusps₂ π x N', cj u V ∈ LevelCusps₂ π x N'
  tV0 : ∀ u ∈ N, ∀ V ∈ LevelVertices₂ π x N, cj u V ∈ LevelVertices₂ π x N
  tF0 : ∀ u ∈ N, ∀ V ∈ LevelFlags₂ π x N, cj u V ∈ LevelFlags₂ π x N
  ends : ∀ C ∈ LevelEdges₂ π x N', ∃ V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 ∧ ∀ W ∈ LevelVertices₂ π x N', C ≤ W → W = V1 ∨ W = V2
  cuspLeVertex₂ : ∀ C ∈ LevelCusps₂ π x N', ∃ V ∈ LevelVertices₂ π x N', C ≤ V
  disj : Disjoint (LevelEdges₂ π x N') (LevelCusps₂ π x N')
  conn : ∀ (U : Subgroup π.ker) (b : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → U ≤ N' →
    (∀ V ∈ LevelVertices₂ π x N', ∀ u ∈ U, b (cj u V) ↔ b V) →
    (∀ C V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 → (b V1 ↔ b V2)) →
    ∀ V1 ∈ LevelVertices₂ π x N', ∀ V2 ∈ LevelVertices₂ π x N', b V1 ↔ b V2
  op : IsOpen (N' : Set π.ker)
  d1 : ∀ C : Subgroup π.ker, Inv π x N N' C → Im p N C = Op p N
  d2 : ∀ X ∈ LevelFlags₂ π x N', ∀ V ∈ LevelVertices₂ π x N', X ≤ V → ¬ Inv π x N N' X → N ⊓ nz X ≤ nz V
  d3 : ∀ C ∈ LevelCusps₂ π x N', Im p N C ∈ LevelCusps₂ π x N
  lt : ∀ X ∈ LevelVertices₂ π x N ∪ LevelFlags₂ π x N, Op p N < X ∧ X ≤ N ∧ N ⊓ nz X = X
  vf : ∀ V ∈ LevelVertices₂ π x N, V ∉ LevelFlags₂ π x N
  disj0 : Disjoint (LevelEdges₂ π x N) (LevelCusps₂ π x N)
  ff : ∀ X ∈ LevelFlags₂ π x N, ∀ Y ∈ LevelFlags₂ π x N, X ≤ Y → X = Y
  cuspVertexUnique : ∀ C ∈ LevelCusps₂ π x N, ∀ V ∈ LevelVertices₂ π x N, ∀ W ∈ LevelVertices₂ π x N, C ≤ V → C ≤ W → W = V
  alv : ∃ A : Subgroup π.ker, HasNontrivialFlagStabiliser π x N N' A
  finE : ∃ (k : ℕ) (C : Fin k → Subgroup π.ker), ∀ W ∈ LevelEdges₂ π x N', ∃ i : Fin k, ∃ u ∈ N, W = cj u (C i)
  finV : ∃ (k : ℕ) (C : Fin k → Subgroup π.ker), ∀ W ∈ LevelVertices₂ π x N', ∃ i : Fin k, ∃ u ∈ N, W = cj u (C i)
  vt0 : ∃ V : Subgroup π.ker, V ∈ LevelVertices₂ π x N ∧ ∃ X ∈ LevelFlags₂ π x N, X ≤ V
  fin : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → Finite (π.ker ⧸ U)

theorem twoLevelCombinatorics_of_isOpen₂ (hL : LevelTrees p) (hO : OneCaseStatement p) (hE : LevelNodeIffTree p) (hD : InvertedEdgeVanishes p) (hAl : Alv_Cut p)
    (hp : p ≠ 2) [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hH : IsClosedSurfaceWeightExtension p π α β x)
    [Fact (HasFiniteProcyclicOrbit π N)] [Fact (HasFiniteProcyclicOrbit π N')] (h1 : IsOpen (N' : Set π.ker)) (h2 : N' ≤ N) (h3 : N ≤ nz N') : TwoLevelCombinatorics₂ π x N N' := by
  have h0 : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono h2 h1
  obtain ⟨d1, d2, d3⟩ := hD hp Γ E π g n α β x hH N N' h1 h2 h3
  obtain ⟨-, -, -, t'⟩ := hL hp Γ E π g n α β x hH N' h1
  obtain ⟨-, -, -, t⟩ := hL hp Γ E π g n α β x hH N h0
  obtain ⟨a1, -, a3, -, a5, a6, a7, -, -, ⟨k, C, hC⟩, a11, -, -, r, V, de, -, hV, -⟩ := hO hp Γ E π g n α β x hH N' h1
  obtain ⟨b1, b2, b3, b4, -, b6, b7, -⟩ := hO hp Γ E π g n α β x hH N h0
  have u' := fun (u : π.ker) (hu : u ∈ N) (X : Subgroup π.ker) => by
    have := t' u X
    simp only [cE_coe_eq_cj, mem_normaliser_iff_conj_eq.1 (h3 hu)] at this
    exact this
  have u0 := fun (u : π.ker) (hu : u ∈ N) (X : Subgroup π.ker) => by
    have := t u X
    simp only [cE_coe_eq_cj, cj_eq_self_of_mem hu] at this
    exact this
  obtain ⟨e1, -, -, e4, -⟩ := hE hp Γ E π g n α β x hH N h0
  have hc : IsClosed (π.ker : Set E) := by
    rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage hH.2.1
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 hc.isCompact
  refine ⟨h2, h3, fun u hu X => (u' u hu X).1, fun u hu X => (u' u hu X).2.1, fun u hu X => (u' u hu X).2.2,
    fun u hu X => (u0 u hu X).1, fun u hu X hX => hX.imp (u0 u hu X).2.1 (u0 u hu X).2.2, fun C hC => ?_,
    fun C hC => ?_, a3, fun U b hU hU' i1 i2 => a11 U b hU hU' i1 fun C hC V1 k1 V2 k2 l1 l2 => ?_, h1, d1, d2, d3,
    fun X hX => (b1 X hX).2, fun V hV => (b2 V hV).1, b3, fun X hX Y hY l => ?_, fun C hC V hV W hW l1 l2 => ?_, ?_,
    ⟨k, C, fun W hW => ?_⟩, ⟨_, V, fun W hW => ?_⟩, ?_, fun U hU => Subgroup.quotient_finite_of_isOpen U hU⟩
  · obtain ⟨V1, k1, V2, k2, e, l1, l2, q⟩ := a5 C hC
    exact ⟨V1, V2, ⟨hC, k1, k2, e, l1, l2⟩, fun W hW l => q W hW (by
      rw [inf_eq_left.2 l]; exact (a1 C (Or.inr (Or.inl hC))).2.1.ne')⟩
  · obtain ⟨V, k1, l, -⟩ := a6 C hC; exact ⟨V, k1, l⟩
  · by_cases e : V1 = V2
    · rw [e]
    · exact i2 C V1 V2 ⟨hC, k1, k2, e, l1, l2⟩
  · by_contra e
    have := b4 X hX Y hY e
    rw [inf_eq_left.2 l] at this
    exact (b1 X (Or.inr hX)).2.1.ne' this
  · obtain ⟨V0, -, -, q⟩ := b6 C hC
    have ne := (b1 C (Or.inr (Or.inr hC))).2.1.ne'
    rw [q V hV (by rwa [inf_eq_left.2 l1]), q W hW (by rwa [inf_eq_left.2 l2])]
  · exact (hAl hp Γ E π g n α β x hH N N' h1 h2 h3).1
  · obtain ⟨i, ⟨u, hu, e⟩, -⟩ := hC.2 W hW; exact ⟨i, u, h2 hu, e⟩
  · obtain ⟨i, ⟨u, hu, e⟩, -⟩ := hV W hW; exact ⟨i, u, h2 hu, e⟩
  · obtain ⟨V, k1⟩ := e1.1 Fact.out
    obtain ⟨C, k2, l⟩ := e4 V k1
    exact ⟨V, k1, C, Or.inl k2, l⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
