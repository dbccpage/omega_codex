import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.ChainsFromWalks
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.Walks

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

variable {X V : Subgroup π.ker}
theorem flagWalk_index_eq_of_related (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') (hX : X ∈ LevelFlags₂ π x N) {M : ℕ}
    {w : ℕ → Subgroup π.ker × Subgroup π.ker} (hw : isMaximalWalk (flagWalkStep π x N N' X) M w) (hv : Im p N (w 0).1 ∈ LevelVertices₂ π x N)
    {i j : ℕ} (hi : i ≤ M) (hj : j ≤ M) (e : conjugateUnderResidual p N (w i) (w j)) : i = j := by
  have nr := alternatingWalk_not_rel_of_lt (flagWalkStep_matching c d hX) hw.1 (not_flagWalkStep_odd_of_image_vertex c hX hv rfl)
  rcases lt_trichotomy i j with l | l | l
  · exact (nr j hj i l e).elim
  · exact l
  · exact (nr i hi j l (residualConj_equivalence.symm e)).elim
theorem exists_chain_over_flag (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') (hX : X ∈ LevelFlags₂ π x N) (hV : V ∈ LevelVertices₂ π x N) (l : X ≤ V) :
    ∃ (m : ℕ) (A : Fin (m + 1) → Subgroup π.ker) (B : Fin m → Subgroup π.ker) (X' : Subgroup π.ker),
      Chain π x N N' V X m A B X' := by
  obtain ⟨V', hV', rfl⟩ := d.i3 V hV
  obtain ⟨Y, y1, y2, y3, -⟩ := (d.i4 V' hV' hV).2 X hX l
  obtain ⟨M, w, w0, hw⟩ := exists_flagWalk (a := (V', Y)) c d hX hV
  have val := isVertexFlagOver_of_flagWalk hw (by rw [w0]; exact ⟨hV', y1, y2, y3⟩)
  have e0 : Im p N (w 0).1 = Im p N V' := by rw [w0]
  have hv : Im p N (w 0).1 ∈ LevelVertices₂ π x N := e0 ▸ hV
  have f1 : ∀ i : ℕ, 2 * i ≤ M → (w (2 * i - 1)).1 = (w (2 * i)).1 := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact (((hw.1 (2 * i + 1) (by omega)).2.2.2 (by omega)).1).symm
  have f2 : ∀ k < M, k % 2 = 1 → Im p N (w k).1 = X := fun k hk e => ((hw.1 k hk).2.2.2 e).2.1
  have ev : M % 2 = 0 → (w M).2 ∈ LevelCusps₂ π x N' := fun e => (val M le_rfl).2.1.resolve_left fun h =>
    (exists_flagWalkStep_even c (val M le_rfl) h e).elim hw.2
  have od : M % 2 = 1 → Im p N (w M).1 ∈ LevelVertices₂ π x N ∧ Im p N (w M).1 ≠ Im p N V' ∧ X ≤ Im p N (w M).1 := fun e =>
    ⟨(image_mem_levelVertices_or_eq c d hX (val M le_rfl)).resolve_right fun h => (exists_flagWalkStep_odd c d hX (val M le_rfl) h e).elim hw.2,
      fun h => by
        have := flagWalk_index_eq_of_related c d hX hw hv (Nat.zero_le _) le_rfl
          (related_of_image_vertex_eq c d hX (val 0 (Nat.zero_le _)) (val M le_rfl) hv (h.trans e0.symm))
        omega, le_image_of_isVertexFlagOver c (c.lt X (Or.inr hX)).1.ne' (val M le_rfl)⟩
  refine ⟨(M + 1) / 2, fun i => (w (2 * i - 1)).1, fun i => (w (2 * i)).2, if M % 2 = 0 then (w M).2 else ⊥,
    fun i => (val _ (by omega)).1, fun i => ?_, fun i j o ho e => ?_, e0, fun i h1 h2 => ?_, fun h => ?_, fun h => ?_⟩
  · have s := hw.1 (2 * i) (by omega)
    have en := (s.2.2.1 (by omega)).2
    simp only [Fin.val_castSucc, Fin.val_succ, f1 i (by omega), show 2 * ((i : ℕ) + 1) - 1 = 2 * i + 1 by omega]
    exact ⟨en.1, en.2.2.2.2.1, en.2.2.2.2.2, en.2.2.2.1, s.1.2.2.2⟩
  · rcases flagWalkStep_conj_or_related c (by omega) (by omega) (hw.1 (2 * i) (by omega)) (hw.1 (2 * j) (by omega)) ho e with s | s
    · have := flagWalk_index_eq_of_related c d hX hw hv (i := 2 * i) (j := 2 * j) (by omega) (by omega) ⟨o, ho, s.1, e⟩
      exact Fin.ext (by omega)
    · have := flagWalk_index_eq_of_related c d hX hw hv (by omega) (by omega) s
      omega
  · have a1 : (i : ℕ) ≠ 0 := fun e => h1 (Fin.ext e)
    have a2 : (i : ℕ) ≠ (M + 1) / 2 := fun e => h2 (Fin.ext e)
    exact f2 _ (by omega) (by omega)
  · have e : M % 2 = 1 := by
      by_contra q
      exact Set.disjoint_left.1 c.disj0 h ((val M le_rfl).2.2.2 ▸ c.d3 _ (ev (by omega)))
    simp only [Fin.val_last, show 2 * ((M + 1) / 2) - 1 = M by omega]
    exact ⟨by omega, if_neg (by omega), od e⟩
  · have e : M % 2 = 0 := by
      by_contra q
      obtain ⟨a1, a2, a3⟩ := od (by omega)
      exact a2 (c.cuspVertexUnique X h _ hV _ a1 l a3)
    have := f1 (M / 2) (by omega)
    simp only [Fin.val_last, if_pos e, show (M + 1) / 2 = M / 2 by omega]
    refine ⟨fun q => f2 _ (by omega) (by omega), ev e, ?_, (val M le_rfl).2.2.2⟩
    rw [this, show 2 * (M / 2) = M by omega]
    exact (val M le_rfl).2.2.1
theorem exists_flagWalk_of_chain (c : TwoLevelCombinatorics₂ π x N N') (hX : X ∈ LevelFlags₂ π x N) {m : ℕ} {A : Fin (m + 1) → Subgroup π.ker}
    {B : Fin m → Subgroup π.ker} {X' : Subgroup π.ker} (h : Chain π x N N' V X m A B X') :
    ∃ (M : ℕ) (w : ℕ → Subgroup π.ker × Subgroup π.ker), isMaximalWalk (flagWalkStep π x N N' X) M w ∧ isVertexFlagOver₂ π x N N' X (w 0) ∧
      (w 0).1 = A 0 ∧ (∀ i : Fin m, w (2 * i) = (A i.castSucc, B i) ∧ w (2 * i + 1) = (A i.succ, B i)) ∧
      w (2 * m) = (A (Fin.last m), X') ∧ (X ∈ LevelCusps₂ π x N → M = 2 * m) ∧ (X ∈ LevelEdges₂ π x N → M + 1 = 2 * m) := by
  classical
  let w : ℕ → Subgroup π.ker × Subgroup π.ker := fun k =>
    (A ⟨min ((k + 1) / 2) m, by omega⟩, if q : k / 2 < m then B ⟨k / 2, q⟩ else X')
  have w1 : ∀ i : Fin m, w (2 * i) = (A i.castSucc, B i) ∧ w (2 * i + 1) = (A i.succ, B i) := fun i =>
    ⟨Prod.ext (congrArg A (Fin.ext (by simp; omega))) ((dif_pos (by omega)).trans (congrArg B (Fin.ext (by simp)))),
      Prod.ext (congrArg A (Fin.ext (by simp; omega))) ((dif_pos (by omega)).trans (congrArg B (Fin.ext (by simp; omega))))⟩
  have w2 : w (2 * m) = (A (Fin.last m), X') := Prod.ext (congrArg A (Fin.ext (by simp; omega))) (dif_neg (by omega))
  have v1 : ∀ i : Fin m, isVertexFlagOver₂ π x N N' X (A i.castSucc, B i) ∧ isVertexFlagOver₂ π x N N' X (A i.succ, B i) := fun i =>
    ⟨⟨h.vt _, Or.inl (h.ed i).1, (h.ed i).2.1, (h.ed i).2.2.2.2⟩, h.vt _, Or.inl (h.ed i).1, (h.ed i).2.2.1, (h.ed i).2.2.2.2⟩
  have v2 : X ∈ LevelCusps₂ π x N → isVertexFlagOver₂ π x N N' X (A (Fin.last m), X') := fun q =>
    ⟨h.vt _, Or.inr (h.lastC q).2.1, (h.lastC q).2.2⟩
  have cs : (X ∈ LevelEdges₂ π x N ∧ X ∉ LevelCusps₂ π x N ∧ m ≠ 0) ∨ (X ∉ LevelEdges₂ π x N ∧ X ∈ LevelCusps₂ π x N) :=
    hX.imp (fun q => ⟨q, Set.disjoint_left.1 c.disj0 q, (h.lastE q).1⟩) fun q => ⟨Set.disjoint_right.1 c.disj0 q, q⟩
  refine ⟨if X ∈ LevelCusps₂ π x N then 2 * m else 2 * m - 1, w, ⟨fun k hk => ?_, fun b hb => ?_⟩, ?_,
    congrArg A (Fin.ext (by simp)), w1, w2, fun q => if_pos q, fun q => ?_⟩
  · have km : k / 2 < m := by split_ifs at hk <;> omega
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · obtain ⟨i, rfl⟩ : ∃ i : Fin m, k = 2 * i := ⟨⟨_, km⟩, by simp; omega⟩
      rw [(w1 i).1, (w1 i).2]
      exact ⟨(v1 i).1, (v1 i).2, fun _ => ⟨rfl, (h.ed i).1, h.vt _, h.vt _, (h.ed i).2.2.2.1, (h.ed i).2.1,
        (h.ed i).2.2.1⟩, by omega⟩
    · obtain ⟨i, rfl⟩ : ∃ i : Fin m, k = 2 * i + 1 := ⟨⟨_, km⟩, by simp; omega⟩
      by_cases q : (i : ℕ) + 1 < m
      · rw [(w1 i).2, show 2 * (i : ℕ) + 1 + 1 = 2 * ((⟨_, q⟩ : Fin m) : ℕ) from rfl, (w1 _).1]
        refine ⟨(v1 i).2, (v1 _).1, by omega, fun _ => ⟨rfl, h.mid _ (Fin.succ_ne_zero i) fun s => ?_,
          fun ⟨o, ho, _, s⟩ => ?_⟩⟩
        · have := congrArg Fin.val s; simp at this; omega
        · have := congrArg Fin.val (h.inj _ _ o ho s); simp at this
      · have cu : X ∈ LevelCusps₂ π x N := by by_contra s; rw [if_neg s] at hk; omega
        have s : i.succ = Fin.last m := Fin.ext (by simp; omega)
        have := (v1 i).2
        rw [(w1 i).2, show 2 * (i : ℕ) + 1 + 1 = 2 * m by omega, w2, s] at *
        exact ⟨this, v2 cu, by omega, fun _ => ⟨rfl, (h.lastC cu).1 (by omega), fun ⟨o, ho, _, t⟩ =>
          Set.disjoint_right.1 c.disj (h.lastC cu).2.1 ((show X' = _ from t) ▸ c.tE o (proPResidual_le₂ N ho) _ (h.ed i).1)⟩⟩
  · rcases cs with ⟨q1, q2, q3⟩ | ⟨q1, q2⟩
    · rw [if_neg q2] at hb
      have : (w (2 * m - 1)).1 = A (Fin.last m) := congrArg A (Fin.ext (by simp; omega))
      exact not_flagWalkStep_odd_of_image_vertex c hX (by rw [this]; exact (h.lastE q1).2.2.1) (by omega) b hb
    · rw [if_pos q2, w2] at hb
      exact Set.disjoint_right.1 c.disj (h.lastC q2).2.1 (hb.2.2.1 (by omega)).2.1
  · by_cases q : m = 0
    · subst q
      exact w2 ▸ v2 (cs.resolve_left fun s => s.2.2 rfl).2
    · exact (w1 ⟨0, by omega⟩).1 ▸ (v1 ⟨0, by omega⟩).1
  · rw [if_neg (Set.disjoint_left.1 c.disj0 q)]
    have := (h.lastE q).1
    omega

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
