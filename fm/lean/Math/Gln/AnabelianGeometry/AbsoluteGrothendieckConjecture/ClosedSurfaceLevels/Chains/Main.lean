import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.Uniqueness

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}
variable {X : Subgroup π.ker}
variable (π x N N') in
def liesOnFlagWalk (X : Subgroup π.ker) (a : Subgroup π.ker × Subgroup π.ker) : Prop :=
  X ∈ LevelFlags₂ π x N ∧ ∃ (M : ℕ) (w : ℕ → Subgroup π.ker × Subgroup π.ker), isMaximalWalk (flagWalkStep π x N N' X) M w ∧
    isVertexFlagOver₂ π x N N' X (w 0) ∧ Im p N (w 0).1 ∈ LevelVertices₂ π x N ∧ ∃ k ≤ M, conjugateUnderResidual p N (w k) a
theorem isVertexFlagOver_of_liesOnFlagWalk (c : TwoLevelCombinatorics₂ π x N N') {a : Subgroup π.ker × Subgroup π.ker} (h : liesOnFlagWalk π x N N' X a) :
    isVertexFlagOver₂ π x N N' X a := by
  obtain ⟨hX, M, w, a1, a2, -, k, hk, o, ho, e1, e2⟩ := h
  have t := isVertexFlagOver_conj₂ c (proPResidual_le₂ N ho) (isVertexFlagOver_of_flagWalk a1 a2 k hk)
  rwa [conj_flag_eq_of_mem_residual c hX ho, ← e1, ← e2] at t
theorem liesOnFlagWalk_conj (c : TwoLevelCombinatorics₂ π x N N') {a : Subgroup π.ker × Subgroup π.ker} (h : liesOnFlagWalk π x N N' X a) {u : π.ker}
    (hu : u ∈ N) : liesOnFlagWalk π x N N' (cj u X) (cj u a.1, cj u a.2) := by
  obtain ⟨hX, M, w, a1, a2, a3, k, hk, e⟩ := h
  exact ⟨c.tF0 u hu X hX, M, fun k => (cj u (w k).1, cj u (w k).2), ⟨fun k hk => flagWalkStep_conj c hu (a1.1 k hk),
    fun b hb => a1.2 _ (by simpa only [cj_inv_cj₂] using flagWalkStep_conj c (N.inv_mem hu) hb)⟩, isVertexFlagOver_conj₂ c hu a2,
    by rw [Im_cj_of_mem_nz (mem_normaliser_of_mem_level hu)]; exact c.tV0 u hu _ a3, k, hk, residualConj_conj hu e⟩
theorem liesOnFlagWalk_of_step (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') {a b : Subgroup π.ker × Subgroup π.ker} {j : ℕ}
    (h : liesOnFlagWalk π x N N' X a) (s : flagWalkStep π x N N' X j a b) : liesOnFlagWalk π x N N' X b := by
  obtain ⟨hX, M, w, a1, a2, a3, k, hk, e⟩ := h
  exact ⟨hX, M, w, a1, a2, a3, alternatingWalk_closed_under_step (flagWalkStep_matching c d hX) a1 (not_flagWalkStep_odd_of_image_vertex c hX a3 rfl) hk e s⟩
theorem liesOnFlagWalk_of_image_vertex (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') {a : Subgroup π.ker × Subgroup π.ker}
    (hX : X ∈ LevelFlags₂ π x N) (h : isVertexFlagOver₂ π x N N' X a) (hv : Im p N a.1 ∈ LevelVertices₂ π x N) : liesOnFlagWalk π x N N' X a := by
  obtain ⟨M, w, rfl, hw⟩ := exists_flagWalk c d hX hv
  exact ⟨hX, M, w, hw, h, hv, 0, Nat.zero_le _, residualConj_equivalence.refl _⟩
theorem liesOnFlagWalk_switch_flag (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') {W Y0 Y : Subgroup π.ker} (h : liesOnFlagWalk π x N N' X (W, Y0))
    (hY : Y ∈ LevelFlags₂ π x N') (l : Y ≤ W) (al : Im p N Y ≠ Op p N) : liesOnFlagWalk π x N N' (Im p N Y) (W, Y) := by
  have v := isVertexFlagOver_of_liesOnFlagWalk c h
  have v' : isVertexFlagOver₂ π x N N' (Im p N Y) (W, Y) := ⟨v.1, hY, l, rfl⟩
  have f := (d.i2 Y hY).resolve_right al
  rcases image_mem_levelVertices_or_eq c d h.1 v with q | q
  · exact liesOnFlagWalk_of_image_vertex c d f v' q
  obtain rfl : Im p N Y = X := c.ff _ f _ h.1 ((le_image_of_isVertexFlagOver c al v').trans q.le)
  by_cases s : conjugateUnderResidual p N (W, Y0) (W, Y)
  · obtain ⟨hX, M, w, a1, a2, a3, k, hk, e⟩ := h
    exact ⟨hX, M, w, a1, a2, a3, k, hk, residualConj_equivalence.trans e s⟩
  · exact liesOnFlagWalk_of_step (j := 1) c d h ⟨v, v', by omega, fun _ => ⟨rfl, q, s⟩⟩
theorem levelChains_of_hypotheses (hL : LevelTrees p) (hO : OneCaseStatement p) (hN : LevelNodeIffTree p) (hD : InvertedEdgeVanishes p) (hAl : Alv_Cut p)
    (hE : Eq_Cut p) (hI : Id_Cut p) : LevelChains p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ _ h1 h2 h3
  have c := twoLevelCombinatorics_of_isOpen₂ hL hO hN hD hAl hp hH h1 h2 h3
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI hp Γ E π g n α β x hH N N' h1 h2 h3
  have d : LocalFlagConditions π x N N' := ⟨i1, i2, i3, i4, i5⟩
  refine ⟨?_, fun V hV X hX l => ?_⟩
  swap
  · obtain ⟨m, A, B, X', h⟩ := exists_chain_over_flag c d hX hV l
    exact ⟨m, A, B, X', h, chain_unique_up_to_conj c d hX hV h⟩
  have e1 : ∀ W u : _, u ∈ N → (∃ X Y : Subgroup π.ker, liesOnFlagWalk π x N N' X (W, Y)) →
      ∃ X Y : Subgroup π.ker, liesOnFlagWalk π x N N' X (cj u W, Y) := fun W u hu ⟨X, Y, h⟩ => ⟨_, _, liesOnFlagWalk_conj c h hu⟩
  have e2 : ∀ C V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 → Im p N C ≠ Op p N →
      (∃ X Y : Subgroup π.ker, liesOnFlagWalk π x N N' X (V1, Y)) → ∃ X Y : Subgroup π.ker, liesOnFlagWalk π x N N' X (V2, Y) :=
    fun C V1 V2 en al ⟨X, Y, h⟩ => ⟨_, C, liesOnFlagWalk_of_step (j := 0) c d (liesOnFlagWalk_switch_flag c d h (Or.inl en.1) en.2.2.2.2.1 al)
      ⟨⟨en.2.1, Or.inl en.1, en.2.2.2.2.1, rfl⟩, ⟨en.2.2.1, Or.inl en.1, en.2.2.2.2.2, rfl⟩, fun _ => ⟨rfl, en⟩, by omega⟩⟩
  have cn := (hE hp Γ E π g n α β x hH N N' h1 h2 h3).2.1 N (fun W => ∃ X Y : Subgroup π.ker, liesOnFlagWalk π x N N' X (W, Y))
    (Subgroup.isOpen_mono h2 h1) (proPResidual_le₂ N) le_rfl
    (fun W _ u hu => ⟨fun h => by simpa only [cj_inv_cj₂] using e1 _ _ (N.inv_mem hu) h, e1 W u hu⟩)
    fun C V1 V2 en al => ⟨e2 C V1 V2 en al, e2 C V2 V1 (ends_symm₂ en) al⟩
  obtain ⟨V, hV, X, hX, l⟩ := c.vt0
  obtain ⟨V', hV', rfl⟩ := i3 V hV
  obtain ⟨Y, y1, y2, y3, -⟩ := (i4 V' hV' hV).2 X hX l
  have key : ∀ C ∈ LevelCusps₂ π x N', ∃ (M : ℕ) (w : ℕ → Subgroup π.ker × Subgroup π.ker) (W : Subgroup π.ker),
      isMaximalWalk (flagWalkStep π x N N' (Im p N C)) M w ∧ isVertexFlagOver₂ π x N N' (Im p N C) (w 0) ∧ Im p N (w 0).1 ∈ LevelVertices₂ π x N ∧
      conjugateUnderResidual p N (w M) (W, C) := fun C hC => by
    obtain ⟨W, hW, l'⟩ := c.cuspLeVertex₂ C hC
    have al := (c.lt _ (Or.inr (Or.inr (c.d3 C hC)))).1.ne'
    obtain ⟨_, _, h⟩ := (cn V' W ⟨hV', Y, y1, y2, y3 ▸ (c.lt X (Or.inr hX)).1.ne'⟩ ⟨hW, C, Or.inr hC, l', al⟩).1
      ⟨X, Y, liesOnFlagWalk_of_image_vertex c d hX ⟨hV', y1, y2, y3⟩ hV⟩
    obtain ⟨hX', M, w, a1, a2, a3, k, hk, e⟩ := liesOnFlagWalk_switch_flag c d h (Or.inr hC) l' al
    have mt := flagWalkStep_matching c d hX'
    have fr : ∀ (j : ℕ) (b : Subgroup π.ker × Subgroup π.ker), j % 2 = 0 → ¬ flagWalkStep π x N N' (Im p N C) j (w k) b :=
      fun j b hj s => (mt.mv _ _ _ _ s e).elim fun b' t => Set.disjoint_right.1 c.disj hC (t.2.2.1 hj).2.1
    refine ⟨M, w, W, a1, a2, a3, ?_⟩
    rcases hk.lt_or_eq with q | rfl
    swap
    · exact e
    rcases Nat.mod_two_eq_zero_or_one k with s | s
    · exact (fr k _ s (a1.1 k q)).elim
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
      exact (fr j _ (by omega) (mt.sym _ _ _ (a1.1 j hk))).elim
  intro C hC C' hC' e
  obtain ⟨M, w, W, a1, a2, a3, a4⟩ := key C hC
  obtain ⟨M', w', W', b1, b2, b3, b4⟩ := key C' hC'
  rw [← e] at b1 b2
  have cu := c.d3 C hC
  have al := (c.lt _ (Or.inr (Or.inr cu))).1.ne'
  obtain ⟨rfl, q⟩ := alternatingWalk_unique (flagWalkStep_matching c d (Or.inr cu)) a1 b1 (related_of_image_vertex_eq c d (Or.inr cu) a2 b2 a3
    (c.cuspVertexUnique _ cu _ a3 _ b3 (le_image_of_isVertexFlagOver c al a2) (le_image_of_isVertexFlagOver c al b2)))
  obtain ⟨o, ho, -, s⟩ := residualConj_equivalence.trans (residualConj_equivalence.trans (residualConj_equivalence.symm a4) (q M le_rfl)) b4
  exact ⟨o, ho, s⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
