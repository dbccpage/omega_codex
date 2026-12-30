import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.ChainUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.ChainFromWalk

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}
variable {X V : Subgroup π.ker}
theorem chain_unique_up_to_conj (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') (hX : X ∈ LevelFlags₂ π x N) (hV : V ∈ LevelVertices₂ π x N)
    {m : ℕ} {A : Fin (m + 1) → Subgroup π.ker} {B : Fin m → Subgroup π.ker} {X' : Subgroup π.ker}
    (h : Chain π x N N' V X m A B X') (m2 : ℕ) (A2 : Fin (m2 + 1) → Subgroup π.ker) (B2 : Fin m2 → Subgroup π.ker)
    (X2 : Subgroup π.ker) (h2 : Chain π x N N' V X m2 A2 B2 X2) : ∃ h : m = m2,
      (∀ i : Fin (m + 1), ∃ o ∈ Op p N, A2 (i.cast (congrArg (· + 1) h)) = cj o (A i)) ∧
      (∀ i : Fin m, ∃ o ∈ Op p N, B2 (i.cast h) = cj o (B i) ∧
        A2 (i.cast h).castSucc = cj o (A i.castSucc) ∧ A2 (i.cast h).succ = cj o (A i.succ)) ∧
      ∃ o ∈ Op p N, X2 = cj o X' ∧ A2 (Fin.last m2) = cj o (A (Fin.last m)) := by
  obtain ⟨M, w, a1, a2, a3, a4, a5, a6, a7⟩ := exists_flagWalk_of_chain c hX h
  obtain ⟨M', w', b1, b2, b3, b4, b5, b6, b7⟩ := exists_flagWalk_of_chain c hX h2
  obtain ⟨rfl, q⟩ := alternatingWalk_unique (flagWalkStep_matching c d hX) a1 b1 (related_of_image_vertex_eq c d hX a2 b2 (by rw [a3, h.fst]; exact hV)
    (by rw [a3, b3, h.fst, h2.fst]))
  have mm : m = m2 ∧ 2 * m ≤ M + 1 := by
    rcases hX with s | s
    · have := a7 s; have := b7 s; omega
    · have := a6 s; have := b6 s; omega
  obtain ⟨rfl, le⟩ := mm
  have k2 : ∀ i : Fin m, ∃ o ∈ Op p N, B2 i = cj o (B i) ∧ A2 i.castSucc = cj o (A i.castSucc) ∧
      A2 i.succ = cj o (A i.succ) := fun i => by
    have := q (2 * i) (by omega)
    rw [(a4 i).1, (b4 i).1] at this
    obtain ⟨o, ho, e1, e2⟩ := this
    simp only at e1 e2
    have t := ends_conj c (proPResidual_le₂ N ho) (C := B i) ⟨(h.ed i).1, h.vt _, h.vt _, (h.ed i).2.2.2.1, (h.ed i).2.1, (h.ed i).2.2.1⟩
    rw [← e2] at t
    rcases ends_unique c ⟨(h2.ed i).1, h2.vt _, h2.vt _, (h2.ed i).2.2.2.1, (h2.ed i).2.1, (h2.ed i).2.2.1⟩ t with s | s
    · exact ⟨o, ho, e2, s⟩
    · exact ((h2.ed i).2.2.2.1 (e1.trans s.2.symm)).elim
  have k3 : ∃ o ∈ Op p N, X2 = cj o X' ∧ A2 (Fin.last m) = cj o (A (Fin.last m)) := by
    rcases hX with s | s
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h.lastE s).1
      obtain ⟨o, ho, -, -, e⟩ := k2 (Fin.last k)
      exact ⟨o, ho, by rw [(h.lastE s).2.1, (h2.lastE s).2.1, cj, Subgroup.map_bot], e⟩
    · have := q (2 * m) (a6 s).ge
      rw [a5, b5] at this
      exact this.imp fun o ho => ⟨ho.1, ho.2.2, ho.2.1⟩
  refine ⟨rfl, fun i => ?_, k2, k3⟩
  induction i using Fin.lastCases with
  | last => exact k3.imp fun o ho => ⟨ho.1, ho.2.2⟩
  | cast i => exact (k2 i).imp fun o ho => ⟨ho.1, ho.2.2.1⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
