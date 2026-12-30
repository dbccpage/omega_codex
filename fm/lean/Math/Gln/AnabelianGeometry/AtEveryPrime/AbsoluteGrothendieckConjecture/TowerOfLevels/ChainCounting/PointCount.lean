import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.PointCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.OrbitBound02


namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem class_number_succ_le_rank_atEveryPrime (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (m : ℕ) : Φ.n m + 1 ≤ (Φ.M m).R := by
  have hs := (hB0 X A Φ).2.1 m
  have h1 : ∑ _x : Φ.I m, 1 ≤ ∑ x, Φ.m m x :=
    Finset.sum_le_sum fun x _ => ((hB0 X A Φ).1 m x).2.2.2.1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  omega

theorem rank_pred_eq_relIndex_mul_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) {l m : ℕ} (hl : l ≤ m) :
    (Φ.M m).R - 1 = (Φ.V m).relIndex (Φ.V l) * ((Φ.M l).R - 1) ∧ (Φ.V m).relIndex (Φ.V l) ≠ 0 := by
  have hm := (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl' := (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp := (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ (level_subgroup_antitone₂_atEveryPrime Φ hNL hl) (level_subgroup_le_zero_atEveryPrime Φ hNL l)
  have hpos : 0 < (Φ.V m).relIndex (Φ.V 0) :=
    lt_of_lt_of_le (pow_pos (Fact.out : p.Prime).pos _) hp
  refine ⟨?_, fun h0 => ?_⟩
  · change (Φ.toScAtEveryPrime.M m).R - 1 = _
    rw [hm, hl', ← mul_assoc]
    exact congrArg (· * _) hmul.symm
  · rw [← hmul, h0, zero_mul] at hpos; exact lt_irrefl _ hpos

theorem inequivalent_points_card_lt_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (a : Φ.J 0) (l m : ℕ)
    (hlm : l ≤ m) (n : ℕ) (f : Fin n → Φ.J m → Φ.C 0) (hf : ∀ i, f i ∈ Φ.LimitsOfVisiblePoints a m)
    (hd : ∀ i j, ∀ v ∈ Φ.V l, f j = Φ.nF m v (f i) → i = j) : n < (Φ.M l).R := by
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => level_subgroup_le_zero_atEveryPrime Φ hNL l hr
  have hn1 : ∀ i, ∀ r, r ∈ Φ.V l → Φ.nF m r (f i) (Φ.ι0 m a) = 1 := fun i r hr => by
    rw [level_action_base_coord_atEveryPrime Φ hNL m r (hV0 r hr) _ a, (hf i).1]
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      fun i => orbitClasses₈AtEveryPrime Φ l m (f i) := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [orbitClasses₈AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, hv, e1⟩ := hx
    obtain ⟨w, hw, e2⟩ := hx'
    have he := normalised_point_of_class_unique_atEveryPrime Φ hB0 a x _ _ e1 (hn1 i v hv) e2 (hn1 j w hw)
    apply hne
    refine hd i j (w⁻¹ * v) (mul_mem (inv_mem hw) hv) ?_
    rw [level_action_mul_atEveryPrime Φ hNL m _ _ (inv_mem (hV0 w hw)) (hV0 v hv), ← he]
    exact (level_action_inv_atEveryPrime Φ hNL m w (hV0 w hw) _ _ rfl).symm
  have hsum : n * (Φ.V m).relIndex (Φ.V l) ≤ Φ.n m := by
    calc n * (Φ.V m).relIndex (Φ.V l) = ∑ _i : Fin n, (Φ.V m).relIndex (Φ.V l) := by simp
      _ ≤ ∑ i : Fin n, (orbitClasses₈AtEveryPrime Φ l m (f i)).card := Finset.sum_le_sum fun i _ => by
          obtain ⟨x0, -, hx0⟩ := (hf i).2
          exact relIndex_le_card_orbitClasses₈_atEveryPrime Φ hI hNL hPR hB0 hlm a (f i) (hf i).1 x0 hx0
      _ = (Finset.univ.biUnion fun i => orbitClasses₈AtEveryPrime Φ l m (f i)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Φ.I m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Φ.n m := by simp
  have hR := rank_pred_eq_relIndex_mul_atEveryPrime Φ hNL hlm
  have hI1 := class_number_succ_le_rank_atEveryPrime Φ hB0 m
  have hl1 := class_number_succ_le_rank_atEveryPrime Φ hB0 l
  have h2 : n * (Φ.V m).relIndex (Φ.V l) ≤ (Φ.V m).relIndex (Φ.V l) * ((Φ.M l).R - 1) := by
    rw [← hR.1]; omega
  rw [mul_comm] at h2
  have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero hR.2)
  omega

end

end AbsoluteGrothendieck.LevelTower.Cn
