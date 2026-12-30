import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FibreBound

namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (Φ : Fam A)

theorem normalised_point_of_class_unique (hB0 : AncestorLimitsBaseLevel p) {m : ℕ} (a : Φ.J 0) (x : Φ.I m) (y y' : Φ.J m → Φ.C 0)
    (h : Φ.PointTendsToClass m x y) (h1 : y (Φ.ι0 m a) = 1) (h' : Φ.PointTendsToClass m x y') (h1' : y' (Φ.ι0 m a) = 1) : y' = y :=
  (((hB0 X A Φ).1 m x).2.2.1 a y h h1).2.2.1 y' h' h1'

def orbitClasses₈ (l m : ℕ) (y : Φ.J m → Φ.C 0) : Finset (Φ.I m) :=
  Finset.univ.filter fun x => ∃ v ∈ Φ.V l, Φ.PointTendsToClass m x (Φ.nF m v y)

theorem relIndex_le_card_orbitClasses₈ (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) {l m : ℕ} (hl : l ≤ m)
    (a : Φ.J 0) (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) (x0 : Φ.I m) (hx0 : Φ.PointTendsToClass m x0 y) :
    (Φ.V m).relIndex (Φ.V l) ≤ (orbitClasses₈ Φ l m y).card := by
  let F : Finset (Φ.I m) := Finset.univ.filter fun x => Φ.PointTendsToClass m x y
  have hF : (Φ.V m).relIndex (pointStabiliser Φ hNL m y l) ≤ F.card :=
    (relIndex_le_card_ancestorFibreClasses Φ hI hNL hPR y (m - l) l hl (by omega) x0 hx0).trans
      (Finset.card_le_card fun x hx => by
        simp only [ancestorFibreClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [F, hx.1])
  let TT : ∀ r : X.F, r ∈ Φ.V l → ∀ l', Φ.I l' → Φ.I l' := fun r hr => (exists_pair_over_identity Φ hI hPR l r hr).choose
  have hTT := fun r hr => (exists_pair_over_identity Φ hI hPR l r hr).choose_spec
  let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V l then F.image (TT r hr m) else ∅
  have hSr : ∀ r (hr : r ∈ Φ.V l), S r = F.image (TT r hr m) := fun r hr => dif_pos hr
  have hAt : ∀ r (hr : r ∈ Φ.V l) x, x ∈ S r → Φ.PointTendsToClass m x (Φ.nF m r y) := by
    intro r hr x hx
    rw [hSr r hr, Finset.mem_image] at hx
    obtain ⟨x1, hx1, rfl⟩ := hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    exact ((hTT r hr).1 m hl).2.2 x1 y hx1
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => level_subgroup_le_zero Φ hNL l hr
  have key := relIndex_mul_le_card_of_disjoint_cosets (pointStabiliser Φ hNL m y l) (Φ.V l) S (orbitClasses₈ Φ l m y) ((Φ.V m).relIndex (pointStabiliser Φ hNL m y l))
    (fun r hr => by
      rw [hSr r hr, Finset.card_image_of_injective _ ((hTT r hr).1 m hl).1.1]
      exact hF)
    (fun r hr x hx => by
      simp only [orbitClasses₈, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hr, hAt r hr x hx⟩)
    (fun r hr r' hr' x h1 h2 => by
      have e1 := hAt r hr x h1
      have e2 := hAt r' hr' x h2
      have hn : ∀ r, r ∈ Φ.V l → Φ.nF m r y (Φ.ι0 m a) = 1 := fun r hr => by
        rw [level_action_base_coord Φ hNL m r (hV0 r hr) y a, hy1]
      have he := normalised_point_of_class_unique Φ hB0 a x _ _ e1 (hn r hr) e2 (hn r' hr')
      refine ⟨mul_mem (inv_mem hr) hr', ?_⟩
      rw [level_action_mul Φ hNL m _ _ (inv_mem (hV0 r hr)) (hV0 r' hr'), he]
      exact level_action_inv Φ hNL m r (hV0 r hr) y _ rfl)
  have hm := Subgroup.relIndex_mul_relIndex _ _ _ (level_le_pointStabiliser Φ hNL hl y) (pointStabiliser_le_level Φ hNL m y l)
  rw [← hm, mul_comm]
  exact key

end
end AbsoluteGrothendieck.LevelTower.Cn
