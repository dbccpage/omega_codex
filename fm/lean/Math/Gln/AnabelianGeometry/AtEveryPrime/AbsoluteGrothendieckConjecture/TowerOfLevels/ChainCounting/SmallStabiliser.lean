import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.SmallStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.ChainCount


namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem eq_ancestorAtLevel_of_ancestor₂_atEveryPrime {m : ℕ} (x : Φ.I m) {l : ℕ} {x' : Φ.I l} (h : Φ.IsAncestorOf x l x') : ∃ hl : l ≤ m, x' = ancestorAtLevel₅AtEveryPrime Φ x l hl := by
  induction h with
  | refl => exact ⟨le_rfl, (ancestorAtLevel_self₄_atEveryPrime Φ x _).symm⟩
  | step l x'' _ ih =>
    obtain ⟨hl, rfl⟩ := ih
    refine ⟨by omega, ?_⟩
    rw [ancestorAtLevel_of_lt₃_atEveryPrime Φ x l (by omega)]

theorem relIndex_mul_card_le_card_orbitClasses₆_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {l m : ℕ} (hl : l ≤ m)
    (a : Φ.J 0) (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) :
    (pointStabiliserAtEveryPrime Φ hNL m y l).relIndex (Φ.V l) * (Finset.univ.filter fun x => Φ.PointTendsToClass m x y).card ≤
      (orbitClasses₈AtEveryPrime Φ l m y).card := by
  let F : Finset (Φ.I m) := Finset.univ.filter fun x => Φ.PointTendsToClass m x y
  let TT : ∀ r : X.F, r ∈ Φ.V l → ∀ l', Φ.I l' → Φ.I l' := fun r hr => (exists_pair_over_identity_atEveryPrime Φ hI hPR l r hr).choose
  have hTT := fun r hr => (exists_pair_over_identity_atEveryPrime Φ hI hPR l r hr).choose_spec
  let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V l then F.image (TT r hr m) else ∅
  have hSr : ∀ r (hr : r ∈ Φ.V l), S r = F.image (TT r hr m) := fun r hr => dif_pos hr
  have hAt : ∀ r (hr : r ∈ Φ.V l) x, x ∈ S r → Φ.PointTendsToClass m x (Φ.nF m r y) := by
    intro r hr x hx
    rw [hSr r hr, Finset.mem_image] at hx
    obtain ⟨x1, hx1, rfl⟩ := hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    exact ((hTT r hr).1 m hl).2.2 x1 y hx1
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => level_subgroup_le_zero_atEveryPrime Φ hNL l hr
  exact relIndex_mul_le_card_of_disjoint_cosets (pointStabiliserAtEveryPrime Φ hNL m y l) (Φ.V l) S (orbitClasses₈AtEveryPrime Φ l m y) F.card
    (fun r hr => by rw [hSr r hr, Finset.card_image_of_injective _ ((hTT r hr).1 m hl).1.1])
    (fun r hr x hx => by
      simp only [orbitClasses₈AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hr, hAt r hr x hx⟩)
    (fun r hr r' hr' x h1 h2 => by
      have e1 := hAt r hr x h1
      have e2 := hAt r' hr' x h2
      have hn : ∀ r, r ∈ Φ.V l → Φ.nF m r y (Φ.ι0 m a) = 1 := fun r hr => by
        rw [level_action_base_coord_atEveryPrime Φ hNL m r (hV0 r hr) y a, hy1]
      have he := normalised_point_of_class_unique_atEveryPrime Φ hB0 a x _ _ e1 (hn r hr) e2 (hn r' hr')
      refine ⟨mul_mem (inv_mem hr) hr', ?_⟩
      rw [level_action_mul_atEveryPrime Φ hNL m _ _ (inv_mem (hV0 r hr)) (hV0 r' hr'), he]
      exact level_action_inv_atEveryPrime Φ hNL m r (hV0 r hr) y _ rfl)

theorem isClosed_pointStabiliser_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) {j m : ℕ} (hj : j ≤ m) (y : Φ.J m → Φ.C 0) :
    IsClosed (pointStabiliserAtEveryPrime Φ hNL m y j : Set X.F) := by
  refine chainCount_closed (Φ.V j) (Φ.V m) (Subgroup.isClosed_of_isOpen _ (hNL X A Φ.toScAtEveryPrime j).2.2.2.2.2.2.2.1)
    (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.1 _ (fun v hv => hv.1) ?_
  intro v hv w hw
  have hwj : w ∈ Φ.V j := level_subgroup_antitone₂_atEveryPrime Φ hNL hj hw
  change (v * w ∈ Φ.V j ∧ Φ.nF m (v * w) y = y) ↔ (v ∈ Φ.V j ∧ Φ.nF m v y = y)
  rw [level_action_mul_atEveryPrime Φ hNL m v w (level_subgroup_le_zero_atEveryPrime Φ hNL j hv) (level_subgroup_le_zero_atEveryPrime Φ hNL m hw), level_action_eq_self_of_mem_atEveryPrime Φ hNL m w hw]
  exact ⟨fun h => ⟨hv, h.2⟩, fun h => ⟨mul_mem hv hwj, h.2⟩⟩

theorem pointStabiliser_le_level_of_free_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (a : Φ.J 0) (y : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y) (hF : FreeAtEveryPrime Φ y)
    (l : ℕ) : ∃ m1, ∀ m, m1 ≤ m → pointStabiliserAtEveryPrime Φ hNL m (y m) 0 ≤ Φ.V l := by
  let D : ℕ → Set X.F := fun m => (pointStabiliserAtEveryPrime Φ hNL m (y m) 0 : Set X.F) ∩ (Φ.V l : Set X.F)ᶜ
  have hdec : ∀ m, D (m + 1) ⊆ D m := by
    intro m v hv
    refine ⟨⟨hv.1.1, funext fun j => ?_⟩, hv.2⟩
    have hym : y m = fun j => y (m + 1) ((Φ.s m).ι j) := funext fun j => ((hy m).2 j).symm
    rw [hym, ← level_action_restrict_atEveryPrime Φ hNL m v hv.1.1, hv.1.2]
  have hdec' : ∀ M d, D (M + d) ⊆ D M := by
    intro M d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hdec (M + d)).trans ih
  have hcl : ∀ m, IsClosed (D m) := fun m =>
    (isClosed_pointStabiliser_atEveryPrime Φ hNL (Nat.zero_le m) (y m)).inter
      (Subgroup.isOpen_of_mem_nhds _ ((hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.1.mem_nhds (Φ.V l).one_mem)).isClosed_compl
  by_contra hne
  have hne' : ∀ m, (D m).Nonempty := by
    intro m
    by_contra h0
    apply hne
    refine ⟨m, fun m' hm' v hv => ?_⟩
    by_contra hvl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    exact h0 ⟨v, hdec' m d ⟨hv, hvl⟩⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hdec hne'
    ((hcl 0).isCompact) hcl
  rw [Set.mem_iInter] at hv
  have h1 : v = 1 := hF v (hv 0).1.1 fun m => (hv m).1.2
  exact (hv 0).2 (h1 ▸ (Φ.V l).one_mem)

end

end AbsoluteGrothendieck.LevelTower.Cn
