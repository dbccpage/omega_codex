import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.ConjugacyMatchings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.CardinalityBound

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ch (IsAlternatingMatching isMaximalWalk alternatingWalk_closed_under_step residualConj_equivalence exists_alternatingWalk alternatingWalk_not_rel_of_lt conjugateUnderResidual residualConj_conj alternatingWalk_unique)
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch.LocalFlagConditions
end AbsoluteGrothendieck.ClosedGroupLevels.Ch.LocalFlagConditions
namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch.FlagsOverFlagAuxiliary
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ch.IsAlternatingMatching (eqv fn irr mk mv per sym)
end AbsoluteGrothendieck.ClosedGroupLevels.Ch.FlagsOverFlagAuxiliary

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

variable (π x N N') in
def isVertexFlagOver₂ (X : Subgroup π.ker) (a : Subgroup π.ker × Subgroup π.ker) : Prop :=
  a.1 ∈ LevelVertices₂ π x N' ∧ a.2 ∈ LevelFlags₂ π x N' ∧ a.2 ≤ a.1 ∧ Im p N a.2 = X
variable (π x N N') in
def flagWalkStep (X : Subgroup π.ker) (k : ℕ) (a b : Subgroup π.ker × Subgroup π.ker) : Prop :=
  isVertexFlagOver₂ π x N N' X a ∧ isVertexFlagOver₂ π x N N' X b ∧ (k % 2 = 0 → b.2 = a.2 ∧ Ends π x N' a.2 a.1 b.1) ∧
    (k % 2 = 1 → b.1 = a.1 ∧ Im p N a.1 = X ∧ ¬ conjugateUnderResidual p N a b)
variable (π x N N') in
structure LocalFlagConditions : Prop where
  i1 : ∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelVertices₂ π x N ∨ Im p N V' ∈ LevelFlags₂ π x N ∨ Im p N V' = Op p N
  i2 : ∀ X' ∈ LevelFlags₂ π x N', Im p N X' ∈ LevelFlags₂ π x N ∨ Im p N X' = Op p N
  i3 : ∀ V ∈ LevelVertices₂ π x N, ∃ V' ∈ LevelVertices₂ π x N', Im p N V' = V
  i4 : ∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelVertices₂ π x N →
    (∀ V'' ∈ LevelVertices₂ π x N', Im p N V'' = Im p N V' → ∃ o ∈ Op p N, V'' = cj o V') ∧
    ∀ X ∈ LevelFlags₂ π x N, X ≤ Im p N V' → ∃ X' ∈ LevelFlags₂ π x N', X' ≤ V' ∧ Im p N X' = X ∧
      ∀ X'' ∈ LevelFlags₂ π x N', X'' ≤ V' → Im p N X'' = X → ∃ o ∈ Op p N ⊓ nz V', X'' = cj o X'
  i5 : ∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelFlags₂ π x N → ∃ X1 ∈ LevelFlags₂ π x N', ∃ X2 ∈ LevelFlags₂ π x N', X1 ≤ V' ∧ X2 ≤ V' ∧
    Im p N X1 = Im p N V' ∧ Im p N X2 = Im p N V' ∧ (∀ s ∈ N ⊓ nz V', X2 ≠ cj s X1) ∧
    ∀ Y ∈ LevelFlags₂ π x N', Y ≤ V' → Im p N Y ≠ Op p N → ∃ o ∈ Op p N ⊓ nz V', Y = cj o X1 ∨ Y = cj o X2
theorem isVertexFlagOver_conj₂ (c : TwoLevelCombinatorics₂ π x N N') {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker}
    {a : Subgroup π.ker × Subgroup π.ker} (h : isVertexFlagOver₂ π x N N' X a) : isVertexFlagOver₂ π x N N' (cj u X) (cj u a.1, cj u a.2) :=
  ⟨c.tV u hu _ h.1, conj_mem_levelFlags c hu h.2.1, cj_le_cj_iff.2 h.2.2.1, by rw [Im_cj_of_mem_nz (mem_normaliser_of_mem_level hu), h.2.2.2]⟩
theorem flagWalkStep_conj (c : TwoLevelCombinatorics₂ π x N N') {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} {k : ℕ}
    {a b : Subgroup π.ker × Subgroup π.ker} (h : flagWalkStep π x N N' X k a b) :
    flagWalkStep π x N N' (cj u X) k (cj u a.1, cj u a.2) (cj u b.1, cj u b.2) :=
  ⟨isVertexFlagOver_conj₂ c hu h.1, isVertexFlagOver_conj₂ c hu h.2.1, fun q => ⟨by rw [(h.2.2.1 q).1], ends_conj c hu (h.2.2.1 q).2⟩,
    fun q => ⟨by rw [(h.2.2.2 q).1], by rw [Im_cj_of_mem_nz (mem_normaliser_of_mem_level hu), (h.2.2.2 q).2.1], fun e => (h.2.2.2 q).2.2 (by
      simpa only [cj_inv_cj₂] using residualConj_conj (N.inv_mem hu) e)⟩⟩
theorem conj_flag_eq_of_mem_residual (c : TwoLevelCombinatorics₂ π x N N') {X : Subgroup π.ker} (hX : X ∈ LevelFlags₂ π x N) {o : π.ker} (ho : o ∈ Op p N) : cj o X = X :=
  cj_eq_self_of_mem ((c.lt X (Or.inr hX)).1.le ho)
theorem exists_two_flag_classes_over₂ (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') {X A : Subgroup π.ker} (hX : X ∈ LevelFlags₂ π x N)
    (hA : A ∈ LevelVertices₂ π x N') (e : Im p N A = X) : ∃ X1 X2 : Subgroup π.ker, isVertexFlagOver₂ π x N N' X (A, X1) ∧
      isVertexFlagOver₂ π x N N' X (A, X2) ∧ ¬ conjugateUnderResidual p N (A, X1) (A, X2) ∧
      ∀ Y : Subgroup π.ker, isVertexFlagOver₂ π x N N' X (A, Y) → conjugateUnderResidual p N (A, X1) (A, Y) ∨ conjugateUnderResidual p N (A, X2) (A, Y) := by
  obtain ⟨X1, a1, X2, a2, l1, l2, e1, e2, q1, q2⟩ := d.i5 A hA (e ▸ hX)
  refine ⟨X1, X2, ⟨hA, a1, l1, e1.trans e⟩, ⟨hA, a2, l2, e2.trans e⟩,
    fun ⟨o, ho, f, g⟩ => q1 o ⟨proPResidual_le₂ N ho, mem_normaliser_iff_conj_eq.2 f.symm⟩ g, fun Y hY => ?_⟩
  obtain ⟨o, ho, h⟩ := q2 Y hY.2.1 hY.2.2.1 (by rw [hY.2.2.2]; exact (c.lt X (Or.inr hX)).1.ne')
  exact h.imp (fun h => ⟨o, ho.1, (mem_normaliser_iff_conj_eq.1 ho.2).symm, h⟩) fun h => ⟨o, ho.1, (mem_normaliser_iff_conj_eq.1 ho.2).symm, h⟩
theorem flagWalkStep_matching (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') {X : Subgroup π.ker} (hX : X ∈ LevelFlags₂ π x N) :
    IsAlternatingMatching (conjugateUnderResidual p N) (flagWalkStep π x N N' X) := by
  have q := residualConj_equivalence (p := p) (N := N)
  refine ⟨q, fun i j e => by unfold flagWalkStep; rw [e], fun k a b h => ⟨h.2.1, h.1, fun e => ⟨(h.2.2.1 e).1.symm,
    (h.2.2.1 e).1 ▸ ends_symm₂ (h.2.2.1 e).2⟩, fun e => ⟨(h.2.2.2 e).1.symm, (h.2.2.2 e).1 ▸ (h.2.2.2 e).2.1,
    fun f => (h.2.2.2 e).2.2 (q.symm f)⟩⟩, ?_, ?_, ?_⟩
  · rintro k ⟨A, Y⟩ ⟨B, Z⟩ ⟨A', Y'⟩ ⟨B', Z'⟩ h h' ⟨o, ho, e1, e2⟩
    simp only at e1 e2
    subst e1 e2
    have t := flagWalkStep_conj c (proPResidual_le₂ N ho) h
    rw [conj_flag_eq_of_mem_residual c hX ho] at t
    refine q.trans (y := (cj o B, cj o Z)) ⟨o, ho, rfl, rfl⟩ ?_
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · obtain ⟨f1, g1⟩ := t.2.2.1 e
      obtain ⟨f2, g2⟩ := h'.2.2.1 e
      simp only at f1 g1 f2 g2
      rcases ends_unique c g1 g2 with ⟨-, s⟩ | ⟨s, -⟩
      · rw [s, f1, f2]; exact q.refl _
      · exact (g2.2.2.2.1 s).elim
    · obtain ⟨f1, g1, n1⟩ := t.2.2.2 e
      obtain ⟨f2, -, n2⟩ := h'.2.2.2 e
      simp only at f1 g1 f2 n1
      subst f2
      have v1 := t.2.1
      rw [f1] at n1 v1 ⊢
      obtain ⟨X1, X2, -, -, -, s⟩ := exists_two_flag_classes_over₂ c d hX t.1.1 g1
      rcases s _ t.1 with s1 | s1 <;> rcases s _ v1 with s2 | s2 <;> rcases s _ h'.2.1 with s3 | s3 <;>
        first | exact q.trans (q.symm s2) s3 | exact (n1 (q.trans (q.symm s1) s2)).elim | exact (n2 (q.trans (q.symm s1) s3)).elim
  · intro k a b h r
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · obtain ⟨o, ho, e1, e2⟩ := r
      obtain ⟨f, g⟩ := h.2.2.1 e
      exact (c.lt X (Or.inr hX)).1.ne' (h.1.2.2.2 ▸ c.d1 _ ⟨o, proPResidual_le₂ N ho, _, _, g, by rw [← e2, f], e1.symm⟩)
    · exact (h.2.2.2 e).2.2 r
  · rintro k a b ⟨A', Y'⟩ h ⟨o, ho, e1, e2⟩
    simp only at e1 e2
    subst e1 e2
    have t := flagWalkStep_conj c (proPResidual_le₂ N ho) h
    rw [conj_flag_eq_of_mem_residual c hX ho] at t
    exact ⟨_, t⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
