import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FreeChainStabilizer

namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (Φ : Fam A)

theorem eventually_ncard_ancestors_lt_of_free₂ (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) (a : Φ.J 0)
    (y : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y) (hF : Free Φ y) (l : ℕ) : ∃ m1, ∀ m, m1 ≤ m →
      {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₆ m x (y m) ∧ Φ.IsAncestor₆ x l x'}.ncard < (Φ.M 0).R := by
  obtain ⟨m1, hm1⟩ := eventually_pointStabilizer_le_of_free Φ hNL a y hy hF l
  refine ⟨m1 + l, fun m hm => ?_⟩
  have hl : l ≤ m := by omega
  have hy1 : y m (Φ.ι0 m a) = 1 := (hy m).1.1
  let F : Finset (Φ.I m) := Finset.univ.filter fun x => Φ.PointTendsTo₆ m x (y m)
  let st0 := pointStabilizer₂ Φ hNL m (y m) 0
  have heq : pointStabilizer₂ Φ hNL m (y m) l = st0 :=
    le_antisymm (fun v hv => ⟨levelSubgroup_le_zero₆ Φ hNL l hv.1, hv.2⟩) (fun v hv => ⟨hm1 m (by omega) hv, hv.2⟩)
  let q := (Φ.V m).relIndex st0
  have h1 : st0.relIndex (Φ.V 0) * F.card ≤ Φ.n m :=
    (relIndex_mul_card_at_le_card_orbitClasses Φ hI hNL hPR hB0 (Nat.zero_le m) a (y m) hy1).trans
      ((Finset.card_le_univ _).trans (by simp))
  have h2 := card_classes_succ_le_R₃ Φ hB0 m
  have h20 := card_classes_succ_le_R₃ Φ hB0 0
  have hR := R_sub_one_eq_relIndex_mul₃ Φ hNL (Nat.zero_le m)
  have hmul : q * st0.relIndex (Φ.V 0) = (Φ.V m).relIndex (Φ.V 0) :=
    Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le_pointStabilizer Φ hNL (Nat.zero_le m) (y m)) (pointStabilizer_le Φ hNL m (y m) 0)
  have hq0 : q ≠ 0 := fun h => hR.2 (by rw [← hmul, h, zero_mul])
  have hs0 : st0.relIndex (Φ.V 0) ≠ 0 := fun h => hR.2 (by rw [← hmul, h, mul_zero])
  have hFc : F.card ≤ q * ((Φ.M 0).R - 1) := by
    have h3 : st0.relIndex (Φ.V 0) * F.card ≤ st0.relIndex (Φ.V 0) * (q * ((Φ.M 0).R - 1)) := by
      calc st0.relIndex (Φ.V 0) * F.card ≤ Φ.n m := h1
        _ ≤ (Φ.M m).R - 1 := by omega
        _ = st0.relIndex (Φ.V 0) * (q * ((Φ.M 0).R - 1)) := by rw [hR.1, ← hmul]; ring
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hs0)
  let G := F.image fun x => ancestorAtLevel₄ Φ x l hl
  have hG : q * G.card ≤ F.card := by
    refine Finset.mul_card_image_le_card F q fun b hb => ?_
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hb
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx0
    have ht := relIndex_le_card_ancestorFiber Φ hI hNL hPR (y m) (m - l) l hl (by omega) x0 hx0
    rw [heq] at ht
    refine ht.trans (Finset.card_le_card fun x hx => ?_)
    simp only [ancestorFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [F, hx.1, hx.2]
  have hsub : {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₆ m x (y m) ∧ Φ.IsAncestor₆ x l x'} ⊆ ↑G := by
    rintro x' ⟨x, hx, ha⟩
    obtain ⟨hl', rfl⟩ := eq_ancestor_of_anc Φ x ha
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, by simp [F, hx], rfl⟩)
  have h4 := Set.ncard_le_ncard hsub (Finset.finite_toSet G)
  rw [Set.ncard_coe_finset] at h4
  have h5 : G.card ≤ (Φ.M 0).R - 1 :=
    Nat.le_of_mul_le_mul_left (hG.trans hFc) (Nat.pos_of_ne_zero hq0)
  omega

theorem orbitCountBound_of_pairsPermuteClasses₂ (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) : OrbitCountBound p :=
  fun _ _ _ Φ a => ⟨fun l m hlm n f hf hd => card_inequivalent_limit_points_lt Φ hI hNL hPR hB0 a l m hlm n f hf hd,
    fun l n f hf hd => card_inequivalent_chains_lt Φ hI hNL hPR hB0 a l n f hf hd,
    fun y hy hF l => eventually_ncard_ancestors_lt_of_free₂ Φ hI hNL hPR hB0 a y hy hF l⟩

end
end AbsoluteGrothendieck.W77.ChainCounting
