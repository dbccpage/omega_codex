import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.InvariantFamilies

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {a b : ℕ}
  {N N' : Subgroup F} {S T : Set (Subgroup F)} {V : Fin a → Subgroup F} {C : Fin b → Subgroup F} {D : GraphActionData N a b}
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem conjSubgroup_conjSubgroup_coe_mul (g h : N) (X : Subgroup F) : cj (g : F) (cj (h : F) X) = cj ((g * h : N) : F) X := (cj_mul_left _ _ _).symm
omit [IsTopologicalGroup F] in
theorem graphDatum_connected_of_invariant (H : Sp S T V C D) (hN : IsOpen (N : Set F)) (hN' : IsOpen (N' : Set F))
    (h : ∀ (U : Subgroup F) (c : Subgroup F → Prop), IsOpen (U : Set F) → U ≤ N' →
      (∀ W ∈ S, ∀ u ∈ U, c (cj u W) ↔ c W) → (∀ X ∈ T, ∀ V1 ∈ S, ∀ V2 ∈ S, X ≤ V1 → X ≤ V2 → (c V1 ↔ c V2)) →
      ∀ V1 ∈ S, ∀ V2 ∈ S, c V1 ↔ c V2) : D.Con p := by
  intro U f hU f1 f2 f3 i i' g g'
  obtain ⟨f', e⟩ := H.fn f f1
  have k := h (U.map N.subtype ⊓ N') (fun W => f' W = f i' g') ((hN.isOpenEmbedding_subtypeVal.isOpenMap _ hU).inter hN')
    inf_le_right ?_ ?_ _ (H.av g g.2 _ (H.rv.1 i)) _ (H.av g' g'.2 _ (H.rv.1 i'))
  · rw [e, e] at k; exact k.2 rfl
  · rintro W hW _ ⟨⟨u, hu, rfl⟩, -⟩
    obtain ⟨i, g, rfl⟩ := H.exists_eq_conj_vertex hW
    rw [Subgroup.subtype_apply, conjSubgroup_conjSubgroup_coe_mul, e, e, f2 _ _ u hu]
  · intro X hX V1 h1 V2 h2 l1 l2
    obtain ⟨j, g, rfl⟩ := H.exc hX
    have k : f' (cj (g : F) (D.e2 V j)) = f' (cj (g : F) (D.e1 V j)) := by
      rw [GraphActionData.e1, GraphActionData.e2, conjSubgroup_conjSubgroup_coe_mul, conjSubgroup_conjSubgroup_coe_mul, e, e, f3]
    rcases H.ends j g h1 l1 with rfl | rfl <;> rcases H.ends j g h2 l2 with rfl | rfl <;> simp only [k]
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem exists_oriented_edge_function (H : Sp S T V C D) (η : Fin b → N → ZMod p)
    (h : ∀ (j : Fin b) (g : N), ∀ t ∈ D.R j, (D.FixesEnds j t → η j (g * t) = η j g) ∧ (D.SwapsEnds j t → η j (g * t) = - η j g)) :
    ∃ η' : Subgroup F → Subgroup F → ZMod p, ∀ (j : Fin b) (g : N),
      η' (cj (g : F) (C j)) (cj (g : F) (D.e2 V j)) = η j g ∧ η' (cj (g : F) (C j)) (cj (g : F) (D.e1 V j)) = - η j g := by
  let Rl : Subgroup F → Subgroup F → ZMod p → Prop := fun X W z => ∃ (j : Fin b) (g : N), X = cj (g : F) (C j) ∧
    ((W = cj (g : F) (D.e2 V j) ∧ z = η j g) ∨ (W = cj (g : F) (D.e1 V j) ∧ z = - η j g))
  have un : ∀ (X W : Subgroup F) (z z' : ZMod p), Rl X W z → Rl X W z' → z = z' := by
    rintro X W z z' ⟨j, g, rfl, k⟩ ⟨j', g', e, k'⟩
    obtain ⟨rfl, ht⟩ := (characterCount_key H.rc H.ac).1 e
    rw [← H.r] at ht
    obtain ⟨t, rfl⟩ : ∃ t : N, g' = g * t := ⟨g⁻¹ * g', by simp⟩
    rw [inv_mul_cancel_left] at ht
    have ne : cj (g : F) (D.e1 V j) ≠ cj (g : F) (D.e2 V j) := fun h => H.ne j (cj_eq_cj_iff.1 h)
    rw [← conjSubgroup_conjSubgroup_coe_mul, ← conjSubgroup_conjSubgroup_coe_mul] at k'
    rcases H.fixes_or_swaps ht with d | d
    · rw [(h j g t ht).1 d, (H.fx.1 d).1, (H.fx.1 d).2] at k'; grind
    · rw [(h j g t ht).2 d, (H.swapsEnds_iff.1 d).1, (H.swapsEnds_iff.1 d).2] at k'; grind
  refine ⟨fun X W => Classical.epsilon (Rl X W), fun j g => ⟨?_, ?_⟩⟩
  · have : Rl _ _ _ := ⟨j, g, rfl, Or.inl ⟨rfl, rfl⟩⟩
    exact un _ _ _ _ (Classical.epsilon_spec ⟨_, this⟩) this
  · have : Rl _ _ _ := ⟨j, g, rfl, Or.inr ⟨rfl, rfl⟩⟩
    exact un _ _ _ _ (Classical.epsilon_spec ⟨_, this⟩) this
omit [IsTopologicalGroup F] in
theorem Exa_of_exists_potential (H : Sp S T V C D) (hN : IsOpen (N : Set F)) (hN' : IsOpen (N' : Set F))
    (h : ∀ (U : Subgroup F) (η : Subgroup F → Subgroup F → ZMod p), IsOpen (U : Set F) → U ≤ N' →
      (∀ X V1 V2 : Subgroup F, (X ∈ T ∧ V1 ∈ S ∧ V2 ∈ S ∧ V1 ≠ V2 ∧ X ≤ V1 ∧ X ≤ V2) →
        η X V1 + η X V2 = 0 ∧ ∀ u ∈ U, η (cj u X) (cj u V1) = η X V1) →
      ∃ (f : Subgroup F → ZMod p) (U2 : Subgroup F), IsOpen (U2 : Set F) ∧ U2 ≤ U ∧
        (∀ W ∈ S, ∀ u ∈ U2, f (cj u W) = f W) ∧
        ∀ X V1 V2 : Subgroup F, (X ∈ T ∧ V1 ∈ S ∧ V2 ∈ S ∧ V1 ≠ V2 ∧ X ≤ V1 ∧ X ≤ V2) → f V2 - f V1 = η X V2) :
    D.InvariantFamilyCondition p := by
  intro U η hU f1 f2
  obtain ⟨η', e⟩ := exists_oriented_edge_function H η f2
  obtain ⟨f, U2, g1, -, g2, g3⟩ := h (U.map N.subtype ⊓ N') η'
    ((hN.isOpenEmbedding_subtypeVal.isOpenMap _ hU).inter hN') inf_le_right (by
      rintro X V1 V2 ⟨hX, h1, h2, ne, l1, l2⟩
      obtain ⟨j, g, rfl⟩ := H.exc hX
      refine ⟨?_, ?_⟩
      · rcases H.ends j g h1 l1 with rfl | rfl <;> rcases H.ends j g h2 l2 with rfl | rfl <;>
          simp [(e j g).1, (e j g).2] at ne ⊢
      · rintro _ ⟨⟨u, hu, rfl⟩, -⟩
        rcases H.ends j g h1 l1 with rfl | rfl <;>
          simp only [Subgroup.subtype_apply, conjSubgroup_conjSubgroup_coe_mul, (e j _).1, (e j _).2, f1 _ _ u hu])
  refine ⟨fun i g => f (cj (g : F) (V i)), U2.subgroupOf N, g1.preimage continuous_subtype_val, fun i g s hs => ?_,
    fun i g u hu => ?_, fun j g => ?_⟩
  · exact congrArg f (H.key.2 ⟨rfl, by simpa using hs⟩).symm
  · beta_reduce; rw [← conjSubgroup_conjSubgroup_coe_mul]; exact g2 _ (H.av g g.2 _ (H.rv.1 i)) _ hu
  · beta_reduce; rw [← conjSubgroup_conjSubgroup_coe_mul, ← conjSubgroup_conjSubgroup_coe_mul, ← (e j g).1]
    exact g3 _ _ _ ⟨H.ac g g.2 _ (H.rc.1 j), H.av g g.2 _ (H.m1 j), H.av g g.2 _ (H.m2 j),
      fun h => H.ne j (cj_eq_cj_iff.1 h), cj_le_cj_iff.2 (H.l1 j), cj_le_cj_iff.2 (H.l2 j)⟩
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
