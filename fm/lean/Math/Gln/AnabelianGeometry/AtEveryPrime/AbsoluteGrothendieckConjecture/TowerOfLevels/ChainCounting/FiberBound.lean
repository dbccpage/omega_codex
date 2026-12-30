import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FiberBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Ancestors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Cosets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Pairs


namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def ancestorFiberAtEveryPrime {m : ℕ} (y : Φ.J m → Φ.C 0) (j : ℕ) (hj : j ≤ m) (x : Φ.I m) : Finset (Φ.I m) :=
  Finset.univ.filter fun x'' => Φ.PointTendsTo₆ m x'' y ∧ ancestorAtLevel₄AtEveryPrime Φ x'' j hj = ancestorAtLevel₄AtEveryPrime Φ x j hj

theorem pow_dvd_sub_of_congr_add_atEveryPrime {l : ℕ} (w c : (Φ.M l).B) (a a' : (Φ.M l).B) (h : Φ.CongruentAtLevel₃ l w (c + a)) (h' : Φ.CongruentAtLevel₃ l w (c + a')) :
    ∀ i, (p : ℤ_[p]) ^ Φ.k l ∣ a' i - a i := by
  intro i
  have h3 := dvd_sub (h i) (h' i)
  convert h3 using 1
  simp only [Pi.add_apply]; ring

theorem relIndex_le_card_ancestorFiber_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) {m : ℕ} (y : Φ.J m → Φ.C 0) :
    ∀ e j (hj : j ≤ m), j + e = m → ∀ x : Φ.I m, Φ.PointTendsTo₆ m x y →
      (Φ.V m).relIndex (pointStabilizer₂AtEveryPrime Φ hNL m y j) ≤ (ancestorFiberAtEveryPrime Φ y j hj x).card := by
  intro e
  induction e with
  | zero =>
    intro j hj he x hx
    obtain rfl : j = m := by simpa using he
    rw [Subgroup.relIndex_eq_one.mpr (pointStabilizer_le_atEveryPrime Φ hNL j y j)]
    exact Finset.card_pos.mpr ⟨x, by simp [ancestorFiberAtEveryPrime, hx]⟩
  | succ e ih =>
    intro j hj he x hx
    have hlt : j < m := by omega
    let TT : ∀ r : X.F, r ∈ Φ.V j → ∀ l, Φ.I l → Φ.I l := fun r hr => (exists_class_maps_shifting_clusters_atEveryPrime Φ hI hPR j r hr).choose
    have hTT := fun r hr => (exists_class_maps_shifting_clusters_atEveryPrime Φ hI hPR j r hr).choose_spec
    let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V j then ancestorFiberAtEveryPrime Φ y (j + 1) hlt (TT r hr m x) else ∅
    have hSr : ∀ r (hr : r ∈ Φ.V j), S r = ancestorFiberAtEveryPrime Φ y (j + 1) hlt (TT r hr m x) := fun r hr => dif_pos hr
    have hTa : ∀ r (hr : r ∈ Φ.V j) j' (hj' : j' ≤ m), j ≤ j' → ancestorAtLevel₄AtEveryPrime Φ (TT r hr m x) j' hj' = TT r hr j' (ancestorAtLevel₄AtEveryPrime Φ x j' hj') :=
      fun r hr j' hj' hjj => ancestor_map_comm_atEveryPrime Φ (TT r hr) (fun l hl => ((hTT r hr).1 l hl).2.1) x (m - j') j' (by omega) hjj hj'
    have key := relIndex_mul_le_card_of_disjoint (pointStabilizer₂AtEveryPrime Φ hNL m y (j + 1)) (pointStabilizer₂AtEveryPrime Φ hNL m y j) S (ancestorFiberAtEveryPrime Φ y j hj x)
      ((Φ.V m).relIndex (pointStabilizer₂AtEveryPrime Φ hNL m y (j + 1)))
      (fun r hr => by
        rw [hSr r hr.1]
        refine ih (j + 1) hlt (by omega) _ ?_
        have h1 : Φ.PointTendsTo₆ m (TT r hr.1 m x) (Φ.nF m r y) := ((hTT r hr.1).1 m hlt.le).2.2 x y hx
        have h2 : Φ.nF m r y = y := hr.2
        exact Eq.mp (congrArg (fun w => Φ.PointTendsTo₆ m (TT r hr.1 m x) w) h2) h1)
      (fun r hr x'' hx'' => by
        rw [hSr r hr.1] at hx''
        simp only [ancestorFiberAtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx'' ⊢
        refine ⟨hx''.1, ?_⟩
        rw [ancestor_eq_parent_ancestor_succ_atEveryPrime Φ x'' j hlt, hx''.2, ← ancestor_eq_parent_ancestor_succ_atEveryPrime Φ _ j hlt, hTa r hr.1 j hj le_rfl]
        exact (hTT r hr.1).2.1 _)
      (fun r hr r' hr' x'' h1 h2 => by
        rw [hSr r hr.1] at h1
        rw [hSr r' hr'.1] at h2
        simp only [ancestorFiberAtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have he : TT r hr.1 (j + 1) (ancestorAtLevel₄AtEveryPrime Φ x (j + 1) hlt) = TT r' hr'.1 (j + 1) (ancestorAtLevel₄AtEveryPrime Φ x (j + 1) hlt) := by
          rw [← hTa r hr.1 (j + 1) hlt (by omega), ← hTa r' hr'.1 (j + 1) hlt (by omega), ← h1.2, h2.2]
        have c1 : Φ.CongruentAtLevel₃ j (Φ.clu j (TT r hr.1 (j + 1) (ancestorAtLevel₄AtEveryPrime Φ x (j + 1) hlt)))
            (Φ.clu j (ancestorAtLevel₄AtEveryPrime Φ x (j + 1) hlt) + (Φ.M j).ab r) := (hTT r hr.1).2.2 (ancestorAtLevel₄AtEveryPrime Φ x (j + 1) hlt)
        have c2 : Φ.CongruentAtLevel₃ j (Φ.clu j (TT r' hr'.1 (j + 1) (ancestorAtLevel₄AtEveryPrime Φ x (j + 1) hlt)))
            (Φ.clu j (ancestorAtLevel₄AtEveryPrime Φ x (j + 1) hlt) + (Φ.M j).ab r') := (hTT r' hr'.1).2.2 (ancestorAtLevel₄AtEveryPrime Φ x (j + 1) hlt)
        rw [he] at c1
        have h3 := inv_mul_mem_succ_of_ab_congr₄_atEveryPrime Φ j r r' hr.1 hr'.1 (pow_dvd_sub_of_congr_add_atEveryPrime Φ _ _ _ _ c1 c2)
        exact ⟨h3, ((pointStabilizer₂AtEveryPrime Φ hNL m y j).mul_mem ((pointStabilizer₂AtEveryPrime Φ hNL m y j).inv_mem hr) hr').2⟩)
    have hm := Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le_pointStabilizer_atEveryPrime Φ hNL hlt y) (pointStabilizer_succ_le_atEveryPrime Φ hNL m y j)
    rw [← hm, mul_comm]
    exact key

end

end AbsoluteGrothendieck.W77.ChainCounting
