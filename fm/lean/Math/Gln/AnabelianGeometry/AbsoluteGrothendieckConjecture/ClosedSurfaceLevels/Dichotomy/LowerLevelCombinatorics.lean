import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.CardinalityBound

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

variable (π x N N') in
structure LowerLevelCombinatorics : Prop where
  le : N' ≤ N
  nn : N ≤ nz N'
  tV : ∀ u ∈ N, ∀ V ∈ LevelVertices₂ π x N', cj u V ∈ LevelVertices₂ π x N'
  tE : ∀ u ∈ N, ∀ V ∈ LevelEdges₂ π x N', cj u V ∈ LevelEdges₂ π x N'
  tC : ∀ u ∈ N, ∀ V ∈ LevelCusps₂ π x N', cj u V ∈ LevelCusps₂ π x N'
  ends : ∀ C ∈ LevelEdges₂ π x N', ∃ V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 ∧ ∀ W ∈ LevelVertices₂ π x N', C ≤ W → W = V1 ∨ W = V2
  conn : ∀ (U : Subgroup π.ker) (b : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → U ≤ N' →
    (∀ V ∈ LevelVertices₂ π x N', ∀ u ∈ U, b (cj u V) ↔ b V) →
    (∀ C V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 → (b V1 ↔ b V2)) →
    ∀ V1 ∈ LevelVertices₂ π x N', ∀ V2 ∈ LevelVertices₂ π x N', b V1 ↔ b V2
  op : IsOpen (N' : Set π.ker)
  d1 : ∀ C : Subgroup π.ker, Inv π x N N' C → Im p N C = Op p N
  d2 : ∀ X ∈ LevelFlags₂ π x N', ∀ V ∈ LevelVertices₂ π x N', X ≤ V → ¬ Inv π x N N' X → N ⊓ nz X ≤ nz V
  finE : ∃ (k : ℕ) (C : Fin k → Subgroup π.ker), ∀ W ∈ LevelEdges₂ π x N', ∃ i : Fin k, ∃ u ∈ N, W = cj u (C i)
  finV : ∃ (k : ℕ) (C : Fin k → Subgroup π.ker), ∀ W ∈ LevelVertices₂ π x N', ∃ i : Fin k, ∃ u ∈ N, W = cj u (C i)
  auxiliaryCondition₂ : LevelCusps₂ π x N' = ∅
  vE : ∀ V ∈ LevelVertices₂ π x N', ∃ C ∈ LevelEdges₂ π x N', C ≤ V
  vne : (LevelVertices₂ π x N').Nonempty

theorem lowerLevelCombinatorics_of_hypA (hL : LevelTrees p) (hE : LevelNodeIffTree p) (hO : OneCaseStatement p) (hD : InvertedEdgeVanishes p) (hp : p ≠ 2) [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hH : IsClosedSurfaceWeightExtension p π α β x) [Fact (HasFiniteProcyclicOrbit π N')]
    (h1 : IsOpen (N' : Set π.ker)) (h2 : N' ≤ N) (h3 : N ≤ nz N') : LowerLevelCombinatorics π x N N' := by
  obtain ⟨d1, d2, -⟩ := hD hp Γ E π g n α β x hH N N' h1 h2 h3
  obtain ⟨-, -, -, t'⟩ := hL hp Γ E π g n α β x hH N' h1
  obtain ⟨a1, -, -, -, a5, -, -, -, -, ⟨k, C, hC⟩, a11, -, -, r, V, de, -, hV, -⟩ := hO hp Γ E π g n α β x hH N' h1
  obtain ⟨e1, -, e3, e4, -⟩ := hE hp Γ E π g n α β x hH N' h1
  have u' := fun (u : π.ker) (hu : u ∈ N) (X : Subgroup π.ker) => by
    have := t' u X
    simp only [cE_coe_eq_cj, mem_normaliser_iff_conj_eq.1 (h3 hu)] at this
    exact this
  refine ⟨h2, h3, fun u hu X => (u' u hu X).1, fun u hu X => (u' u hu X).2.1, fun u hu X => (u' u hu X).2.2,
    fun C hC => ?_, fun U b hU hU' i1 i2 => a11 U b hU hU' i1 fun C hC V1 k1 V2 k2 l1 l2 => ?_, h1, d1, d2,
    ⟨k, C, fun W hW => ?_⟩, ⟨_, V, fun W hW => ?_⟩, e3, e4, e1.1 Fact.out⟩
  · obtain ⟨V1, k1, V2, k2, e, l1, l2, q⟩ := a5 C hC
    exact ⟨V1, V2, ⟨hC, k1, k2, e, l1, l2⟩, fun W hW l => q W hW (by
      rw [inf_eq_left.2 l]; exact (a1 C (Or.inr (Or.inl hC))).2.1.ne')⟩
  · by_cases e : V1 = V2
    · rw [e]
    · exact i2 C V1 V2 ⟨hC, k1, k2, e, l1, l2⟩
  · obtain ⟨i, ⟨u, hu, e⟩, -⟩ := hC.2 W hW; exact ⟨i, u, h2 hu, e⟩
  · obtain ⟨i, ⟨u, hu, e⟩, -⟩ := hV W hW; exact ⟨i, u, h2 hu, e⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
