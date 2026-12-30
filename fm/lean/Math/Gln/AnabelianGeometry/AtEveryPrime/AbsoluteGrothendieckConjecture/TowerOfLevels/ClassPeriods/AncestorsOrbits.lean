import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.AncestorsOrbits
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.CompositeSteps

namespace AbsoluteGrothendieck.W77.ClassPeriods
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Φ : FamAtEveryPrime A}

theorem anc_of_anc_parent_atEveryPrime {m l : ℕ} {x : Φ.I (m + 1)} {x' : Φ.I l} (h : Φ.IsAncestor₆ (Φ.par m x) l x') : Φ.IsAncestor₆ x l x' := by
  induction h with
  | refl => exact FamAtEveryPrime.IsAncestor₆.step m x FamAtEveryPrime.IsAncestor₆.refl
  | step l x' _ ih => exact FamAtEveryPrime.IsAncestor₆.step l x' ih

theorem anc_composite_ancestor_atEveryPrime (l : ℕ) : ∀ n (x : Φ.I (l + n)), Φ.IsAncestor₆ x l (ppAAtEveryPrime Φ l n x)
  | 0, _ => FamAtEveryPrime.IsAncestor₆.refl
  | n + 1, x => anc_of_anc_parent_atEveryPrime (m := l + n) (x := x) (anc_composite_ancestor_atEveryPrime l n _)

theorem exists_anc_succ_of_lt_atEveryPrime {m l : ℕ} {x : Φ.I m} {x' : Φ.I l} (h : Φ.IsAncestor₆ x l x') (hl : l < m) :
    ∃ x'', Φ.IsAncestor₆ x (l + 1) x'' ∧ Φ.par l x'' = x' := by
  cases h with
  | refl => exact absurd hl (lt_irrefl _)
  | step _ x'' h => exact ⟨x'', h, rfl⟩

theorem anc_map_of_parent_comm_atEveryPrime {i m l : ℕ} {T : ∀ l, Φ.I l → Φ.I l}
    (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) {x : Φ.I m} {x' : Φ.I l}
    (h : Φ.IsAncestor₆ x l x') : i ≤ l → Φ.IsAncestor₆ (T m x) l (T l x') := by
  induction h with
  | refl => exact fun _ => FamAtEveryPrime.IsAncestor₆.refl
  | step l x' _ ih =>
    intro hl
    rw [← hT l hl]
    exact FamAtEveryPrime.IsAncestor₆.step l _ (ih (by omega))

end

end AbsoluteGrothendieck.W77.ClassPeriods
