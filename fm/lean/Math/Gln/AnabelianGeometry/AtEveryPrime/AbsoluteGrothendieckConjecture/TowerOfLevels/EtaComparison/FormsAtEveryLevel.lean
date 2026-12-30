import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.FormsAtEveryLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.VanishingClasses

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem etaFormsFromLevelLimit_of_ancestorEtaLevelBound_atEveryPrime (hI : InAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (hlev : AncestorEtaLevelBoundAtEveryPrime p) : EtaFormsFromLevelLimitAtEveryPrime p := by
  intro X A hG Φ hB a T f τ q hT hP hQ
  classical
  have hM : ∀ u : Φ.I 0, ∃ M : ℕ, (¬ ∀ (i : ℕ) (j : Φ.J i) (b : Φ.J 0),
      (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) +
        Φ.EtaCoordinatesAtLevelZero u a b * τ (f i j) = 0) →
      ∀ m, M ≤ m → ∀ x : Φ.I m, Φ.PointTendsToClass m x (fun j => τ (f m j)) → Φ.ancestorZero m x ≠ u := by
    intro u
    by_cases hu : ∀ (i : ℕ) (j : Φ.J i) (b : Φ.J 0),
        (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) +
          Φ.EtaCoordinatesAtLevelZero u a b * τ (f i j) = 0
    · exact ⟨0, fun h => absurd hu h⟩
    · push_neg at hu
      obtain ⟨i, j, b, hΔ⟩ := hu
      obtain ⟨M, hM⟩ := eventually_ancestorZero_ne_of_eta_ne₃_atEveryPrime hI hqw hb0 hlev hG Φ hB a T f τ q hT hP hQ i j b u hΔ
      exact ⟨M, fun _ => hM⟩
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm x hx i j b => ?_⟩
  by_contra hne
  refine hM (Φ.ancestorZero m x) (fun h => hne (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left (h i j b))) m
    ((Finset.le_sup (Finset.mem_univ _)).trans hm) x hx rfl

end

end AbsoluteGrothendieck.LevelTower.Pp
