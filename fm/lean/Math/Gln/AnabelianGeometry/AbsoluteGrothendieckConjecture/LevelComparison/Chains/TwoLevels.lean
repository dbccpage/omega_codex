import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation

namespace AbsoluteGrothendieck.LevelTreeComparison.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

variable (π x N N') in
structure TwoLevelCombinatorics : Prop where
  le : N' ≤ N
  nn : N ≤ nz N'
  tV : ∀ u ∈ N, ∀ V ∈ LevelVertices π x N', cj u V ∈ LevelVertices π x N'
  tE : ∀ u ∈ N, ∀ V ∈ LevelEdges π x N', cj u V ∈ LevelEdges π x N'
  tC : ∀ u ∈ N, ∀ V ∈ LevelCusps π x N', cj u V ∈ LevelCusps π x N'
  tV0 : ∀ u ∈ N, ∀ V ∈ LevelVertices π x N, cj u V ∈ LevelVertices π x N
  tF0 : ∀ u ∈ N, ∀ V ∈ LevelFlags π x N, cj u V ∈ LevelFlags π x N
  ends : ∀ C ∈ LevelEdges π x N', ∃ V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 ∧ ∀ W ∈ LevelVertices π x N', C ≤ W → W = V1 ∨ W = V2
  cuspLeVertex : ∀ C ∈ LevelCusps π x N', ∃ V ∈ LevelVertices π x N', C ≤ V
  disj : Disjoint (LevelEdges π x N') (LevelCusps π x N')
  conn : ∀ (U : Subgroup π.ker) (b : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → U ≤ N' →
    (∀ V ∈ LevelVertices π x N', ∀ u ∈ U, b (cj u V) ↔ b V) →
    (∀ C V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 → (b V1 ↔ b V2)) →
    ∀ V1 ∈ LevelVertices π x N', ∀ V2 ∈ LevelVertices π x N', b V1 ↔ b V2
  op : IsOpen (N' : Set π.ker)
  d1 : ∀ C : Subgroup π.ker, Inv π x N N' C → Im p N C = Op p N
  d2 : ∀ X ∈ LevelFlags π x N', ∀ V ∈ LevelVertices π x N', X ≤ V → ¬ Inv π x N N' X → N ⊓ nz X ≤ nz V
  d3 : ∀ C ∈ LevelCusps π x N', Im p N C ∈ LevelCusps π x N
  lt : ∀ X ∈ LevelVertices π x N ∪ LevelFlags π x N, Op p N < X ∧ X ≤ N ∧ N ⊓ nz X = X
  vf : ∀ V ∈ LevelVertices π x N, V ∉ LevelFlags π x N
  disj0 : Disjoint (LevelEdges π x N) (LevelCusps π x N)
  ff : ∀ X ∈ LevelFlags π x N, ∀ Y ∈ LevelFlags π x N, X ≤ Y → X = Y
  cuspVertexUnique : ∀ C ∈ LevelCusps π x N, ∀ V ∈ LevelVertices π x N, ∀ W ∈ LevelVertices π x N, C ≤ V → C ≤ W → W = V
  alv : ∃ A : Subgroup π.ker, HasNonvanishingFlag π x N N' A
  finE : ∃ (k : ℕ) (C : Fin k → Subgroup π.ker), ∀ W ∈ LevelEdges π x N', ∃ i : Fin k, ∃ u ∈ N, W = cj u (C i)
  finV : ∃ (k : ℕ) (C : Fin k → Subgroup π.ker), ∀ W ∈ LevelVertices π x N', ∃ i : Fin k, ∃ u ∈ N, W = cj u (C i)
  vt0 : ∃ V : Subgroup π.ker, V ∈ LevelVertices π x N ∧ ∃ X ∈ LevelFlags π x N, X ≤ V
  fin : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → Finite (π.ker ⧸ U)

theorem twoLevelCombinatorics_of_isOpen (hL : LevelTrees p) (hO : OneCaseStatement p) (hD : InvertedEdgeVanishes p) (hp : p ≠ 2) [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hH : IsMarkedProfiniteSurfaceExtension p π α β x)
    (h1 : IsOpen (N' : Set π.ker)) (h2 : N' ≤ N) (h3 : N ≤ nz N') : TwoLevelCombinatorics π x N N' := by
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
  have c0 : Fin n := ⟨0, hH.2.2.2.1⟩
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
  · obtain ⟨V, k1, l, -⟩ := a6 _ (a7 c0 1).1
    exact ⟨V, k1, _, Or.inr (a7 c0 1).1, l, (b1 _ (Or.inr (Or.inr (d3 _ (a7 c0 1).1)))).2.1.ne'⟩
  · obtain ⟨i, ⟨u, hu, e⟩, -⟩ := hC.2 W hW; exact ⟨i, u, h2 hu, e⟩
  · obtain ⟨i, ⟨u, hu, e⟩, -⟩ := hV W hW; exact ⟨i, u, h2 hu, e⟩
  · obtain ⟨V, k1, l, -⟩ := b6 _ (b7 c0 1).1
    exact ⟨V, k1, _, Or.inr (b7 c0 1).1, l⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.Ch
