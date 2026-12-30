import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.ClusterShift
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FreeChainStabilizer


namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def clusterOrbitClasses₆AtEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) {m : ℕ} (hm : 0 < m) (y : Φ.J m → Φ.C 0) (x : Φ.I m) : Finset (Φ.I m) :=
  Finset.univ.filter fun x' => Φ.PointTendsTo₆ m x' y ∧ ∃ n ∈ pointStabilizer₂AtEveryPrime Φ hNL m y 0,
    Φ.CongruentAtLevel₃ 0 (Φ.clu 0 (ancestorAtLevel₄AtEveryPrime Φ x' (0 + 1) hm)) (Φ.clu 0 (ancestorAtLevel₄AtEveryPrime Φ x (0 + 1) hm) + (Φ.M 0).ab n)

theorem relIndex_le_card_clusterOrbitClasses₄_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) {m : ℕ} (hlt : 0 < m) (y : Φ.J m → Φ.C 0)
    (x : Φ.I m) (hx : Φ.PointTendsTo₆ m x y) : (Φ.V m).relIndex (pointStabilizer₂AtEveryPrime Φ hNL m y 0) ≤ (clusterOrbitClasses₆AtEveryPrime Φ hNL hlt y x).card := by
  choose TT hTT using fun r hr => exists_class_maps_shifting_clusters_atEveryPrime Φ hI hPR 0 r hr
  let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V 0 then ancestorFiberAtEveryPrime Φ y (0 + 1) hlt (TT r hr m x) else ∅
  have hSr : ∀ r (hr : r ∈ Φ.V 0), S r = ancestorFiberAtEveryPrime Φ y (0 + 1) hlt (TT r hr m x) := fun r hr => dif_pos hr
  have hTa : ∀ r (hr : r ∈ Φ.V 0), ancestorAtLevel₄AtEveryPrime Φ (TT r hr m x) (0 + 1) hlt = TT r hr (0 + 1) (ancestorAtLevel₄AtEveryPrime Φ x (0 + 1) hlt) :=
    fun r hr => ancestor_map_comm_atEveryPrime Φ (TT r hr) (fun l hl => ((hTT r hr).1 l hl).2.1) x (m - (0 + 1)) _ (by omega) (by omega) hlt
  have hc : ∀ r (hr : r ∈ Φ.V 0), ∀ x' ∈ S r, Φ.PointTendsTo₆ m x' y ∧
      Φ.CongruentAtLevel₃ 0 (Φ.clu 0 (ancestorAtLevel₄AtEveryPrime Φ x' (0 + 1) hlt)) (Φ.clu 0 (ancestorAtLevel₄AtEveryPrime Φ x (0 + 1) hlt) + (Φ.M 0).ab r) := by
    intro r hr x' hx'
    rw [hSr r hr] at hx'
    simp only [ancestorFiberAtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    refine ⟨hx'.1, ?_⟩
    rw [hx'.2, hTa r hr]
    exact (hTT r hr).2.2 _
  have key := relIndex_mul_le_card_of_disjoint (pointStabilizer₂AtEveryPrime Φ hNL m y (0 + 1)) (pointStabilizer₂AtEveryPrime Φ hNL m y 0) S (clusterOrbitClasses₆AtEveryPrime Φ hNL hlt y x)
    ((Φ.V m).relIndex (pointStabilizer₂AtEveryPrime Φ hNL m y (0 + 1)))
    (fun r hr => by
      rw [hSr r hr.1]
      refine relIndex_le_card_ancestorFiber_atEveryPrime Φ hI hNL hPR y (m - (0 + 1)) (0 + 1) hlt (by omega) _ ?_
      exact Eq.mp (congrArg (fun w => Φ.PointTendsTo₆ m (TT r hr.1 m x) w) hr.2) (((hTT r hr.1).1 m hlt.le).2.2 x y hx))
    (fun r hr x' hx' => by
      simp only [clusterOrbitClasses₆AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hc r hr.1 x' hx').1, r, hr, (hc r hr.1 x' hx').2⟩)
    (fun r hr r' hr' x' h1 h2 =>
      ⟨inv_mul_mem_succ_of_ab_congr₄_atEveryPrime Φ 0 r r' hr.1 hr'.1 (pow_dvd_sub_of_congr_add_atEveryPrime Φ _ _ _ _ (hc r hr.1 x' h1).2 (hc r' hr'.1 x' h2).2),
        ((pointStabilizer₂AtEveryPrime Φ hNL m y 0).mul_mem ((pointStabilizer₂AtEveryPrime Φ hNL m y 0).inv_mem hr) hr').2⟩)
  have hm := Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le_pointStabilizer_atEveryPrime Φ hNL hlt y) (pointStabilizer_succ_le_atEveryPrime Φ hNL m y 0)
  rw [← hm, mul_comm]
  exact key

theorem card_classes_at_le_relIndex_mul₄_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {m : ℕ} (a : Φ.J 0)
    (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) : (Φ.V m).relIndex (pointStabilizer₂AtEveryPrime Φ hNL m y 0) ≠ 0 ∧
    (Finset.univ.filter fun x => Φ.PointTendsTo₆ m x y).card ≤ (Φ.V m).relIndex (pointStabilizer₂AtEveryPrime Φ hNL m y 0) * ((Φ.M 0).R - 1) := by
  have h1 : _ ≤ Φ.n m := (relIndex_mul_card_at_le_card_orbitClasses_atEveryPrime Φ hI hNL hPR hB0 (Nat.zero_le m) a y hy1).trans
      ((Finset.card_le_univ _).trans (by simp))
  have h2 := card_classes_succ_le_R₃_atEveryPrime Φ hB0 m
  have hR := R_sub_one_eq_relIndex_mul₃_atEveryPrime Φ hNL (Nat.zero_le m)
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le_pointStabilizer_atEveryPrime Φ hNL (Nat.zero_le m) y) (pointStabilizer_le_atEveryPrime Φ hNL m y 0)
  have hs0 : (pointStabilizer₂AtEveryPrime Φ hNL m y 0).relIndex (Φ.V 0) ≠ 0 := fun h => hR.2 (by rw [← hmul, h, mul_zero])
  refine ⟨fun h => hR.2 (by rw [← hmul, h, zero_mul]), Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hs0)⟩
  calc _ ≤ Φ.n m := h1
    _ ≤ (Φ.M m).R - 1 := by omega
    _ = _ := by rw [hR.1, ← hmul]; ring

theorem exists_nsmul_shift_congr_ab_sub_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {m : ℕ} (hm : 0 < m)
    (a : Φ.J 0) (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) (u : ℕ → Φ.I m) (hu : ∀ i, Φ.PointTendsTo₆ m (u i) y)
    (c s : (Φ.M 0).B) (hs : ∀ i, Φ.CongruentAtLevel₃ 0 (Φ.clu 0 (ancestorAtLevel₄AtEveryPrime Φ (u i) (0 + 1) hm)) (c + i • s)) :
    ∃ d, 0 < d ∧ d < (Φ.M 0).R ∧ ∃ n ∈ pointStabilizer₂AtEveryPrime Φ hNL m y 0, ∃ n' ∈ pointStabilizer₂AtEveryPrime Φ hNL m y 0,
      Φ.CongruentAtLevel₃ 0 (d • s) ((Φ.M 0).ab n - (Φ.M 0).ab n') := by
  by_contra hne
  have key : ∀ i j : ℕ, i < j → j < (Φ.M 0).R → ∀ x, x ∈ clusterOrbitClasses₆AtEveryPrime Φ hNL hm y (u i) → x ∈ clusterOrbitClasses₆AtEveryPrime Φ hNL hm y (u j) →
      False := by
    intro i j hij hj x h1 h2
    simp only [clusterOrbitClasses₆AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨-, n, hn, e1⟩ := h1
    obtain ⟨-, n', hn', e2⟩ := h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    refine hne ⟨d, by omega, by omega, n, hn, n', hn', fun k => ?_⟩
    have := dvd_sub (dvd_sub (e1 k) (e2 k)) (dvd_sub (hs (i + d) k) (hs i k))
    convert this using 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hdisj : (↑(Finset.range (Φ.M 0).R) : Set ℕ).PairwiseDisjoint fun i => clusterOrbitClasses₆AtEveryPrime Φ hNL hm y (u i) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h (by simpa using hj) x h1 h2
    · exact key j i h (by simpa using hi) x h2 h1
  obtain ⟨hq, hF⟩ := card_classes_at_le_relIndex_mul₄_atEveryPrime Φ hI hNL hPR hB0 a y hy1
  have h0 := card_classes_succ_le_R₃_atEveryPrime Φ hB0 0
  have h3 : (Φ.V m).relIndex (pointStabilizer₂AtEveryPrime Φ hNL m y 0) * (Φ.M 0).R ≤
      (Φ.V m).relIndex (pointStabilizer₂AtEveryPrime Φ hNL m y 0) * ((Φ.M 0).R - 1) :=
    calc _ = ∑ _i ∈ Finset.range (Φ.M 0).R, (Φ.V m).relIndex (pointStabilizer₂AtEveryPrime Φ hNL m y 0) := by simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range (Φ.M 0).R, (clusterOrbitClasses₆AtEveryPrime Φ hNL hm y (u i)).card :=
        Finset.sum_le_sum fun i _ => relIndex_le_card_clusterOrbitClasses₄_atEveryPrime Φ hI hNL hPR hm y _ (hu i)
      _ = _ := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ x hx => by
          simp only [clusterOrbitClasses₆AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.1)
      _ ≤ _ := hF
  have := Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hq)
  omega

end

end AbsoluteGrothendieck.W77.ChainCounting
