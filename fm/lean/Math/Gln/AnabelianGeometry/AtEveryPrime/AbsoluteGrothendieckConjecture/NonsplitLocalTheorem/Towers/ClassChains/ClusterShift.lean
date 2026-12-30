import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.ClusterShift
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.ChainCount


section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem eq_classAncestor_of_anc_atEveryPrime {m : ℕ} (x : Φ.I m) {l : ℕ} {x' : Φ.I l} (h : Φ.IsAncestor₇ x l x') : ∃ hl : l ≤ m, x' = classAncestor₂AtEveryPrime Φ x l hl := by
  induction h with
  | refl => exact ⟨le_rfl, (classAncestor_self₂_atEveryPrime Φ x _).symm⟩
  | step l x'' _ ih =>
    obtain ⟨hl, rfl⟩ := ih
    refine ⟨by omega, ?_⟩
    rw [classAncestor_of_lt₂_atEveryPrime Φ x l (by omega)]

theorem relIndex_mul_card_le_card_orbitClasses₇_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {l m : ℕ} (hl : l ≤ m)
    (a : Φ.J 0) (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) :
    (levelPointStabiliser₄AtEveryPrime Φ hNL m y l).relIndex (Φ.V l) * (Finset.univ.filter fun x => Φ.PointTendsTo₇ m x y).card ≤
      (orbitClasses₉AtEveryPrime Φ l m y).card := by
  let F : Finset (Φ.I m) := Finset.univ.filter fun x => Φ.PointTendsTo₇ m x y
  let TT : ∀ r : X.F, r ∈ Φ.V l → ∀ l', Φ.I l' → Φ.I l' := fun r hr => (exists_class_map_over_inl_atEveryPrime Φ hI hPR l r hr).choose
  have hTT := fun r hr => (exists_class_map_over_inl_atEveryPrime Φ hI hPR l r hr).choose_spec
  let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V l then F.image (TT r hr m) else ∅
  have hSr : ∀ r (hr : r ∈ Φ.V l), S r = F.image (TT r hr m) := fun r hr => dif_pos hr
  have hAt : ∀ r (hr : r ∈ Φ.V l) x, x ∈ S r → Φ.PointTendsTo₇ m x (Φ.nF m r y) := by
    intro r hr x hx
    rw [hSr r hr, Finset.mem_image] at hx
    obtain ⟨x1, hx1, rfl⟩ := hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    exact ((hTT r hr).1 m hl).2.2 x1 y hx1
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => V_le_V_zero_atEveryPrime Φ hNL l hr
  exact relIndex_mul_le_card_of_disjoint_cosets (levelPointStabiliser₄AtEveryPrime Φ hNL m y l) (Φ.V l) S (orbitClasses₉AtEveryPrime Φ l m y) F.card
    (fun r hr => by rw [hSr r hr, Finset.card_image_of_injective _ ((hTT r hr).1 m hl).1.1])
    (fun r hr x hx => by
      simp only [orbitClasses₉AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hr, hAt r hr x hx⟩)
    (fun r hr r' hr' x h1 h2 => by
      have e1 := hAt r hr x h1
      have e2 := hAt r' hr' x h2
      have hn : ∀ r, r ∈ Φ.V l → Φ.nF m r y (Φ.ι0 m a) = 1 := fun r hr => by
        rw [nF_apply_iota0₃_atEveryPrime Φ hNL m r (hV0 r hr) y a, hy1]
      have he := normalised_point_unique_of_at₂_atEveryPrime Φ hB0 a x _ _ e1 (hn r hr) e2 (hn r' hr')
      refine ⟨mul_mem (inv_mem hr) hr', ?_⟩
      rw [nF_mul₃_atEveryPrime Φ hNL m _ _ (inv_mem (hV0 r hr)) (hV0 r' hr'), he]
      exact nF_inv_of_eq₂_atEveryPrime Φ hNL m r (hV0 r hr) y _ rfl)

theorem isClosed_levelPointStabiliser₃_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) {j m : ℕ} (hj : j ≤ m) (y : Φ.J m → Φ.C 0) :
    IsClosed (levelPointStabiliser₄AtEveryPrime Φ hNL m y j : Set X.F) := by
  refine chainCount_closed (Φ.V j) (Φ.V m) (Subgroup.isClosed_of_isOpen _ (hNL X A Φ.toScAtEveryPrime j).2.2.2.2.2.2.2.1)
    (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.1 _ (fun v hv => hv.1) ?_
  intro v hv w hw
  have hwj : w ∈ Φ.V j := V_le_of_le_atEveryPrime Φ hNL hj hw
  change (v * w ∈ Φ.V j ∧ Φ.nF m (v * w) y = y) ↔ (v ∈ Φ.V j ∧ Φ.nF m v y = y)
  rw [nF_mul₃_atEveryPrime Φ hNL m v w (V_le_V_zero_atEveryPrime Φ hNL j hv) (V_le_V_zero_atEveryPrime Φ hNL m hw), nF_eq_self_of_mem₂_atEveryPrime Φ hNL m w hw]
  exact ⟨fun h => ⟨hv, h.2⟩, fun h => ⟨mul_mem hv hwj, h.2⟩⟩

theorem eventually_levelPointStabiliser_le_of_free₂_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (a : Φ.J 0) (y : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y) (hF : FreeAtEveryPrime Φ y)
    (l : ℕ) : ∃ m1, ∀ m, m1 ≤ m → levelPointStabiliser₄AtEveryPrime Φ hNL m (y m) 0 ≤ Φ.V l := by
  let D : ℕ → Set X.F := fun m => (levelPointStabiliser₄AtEveryPrime Φ hNL m (y m) 0 : Set X.F) ∩ (Φ.V l : Set X.F)ᶜ
  have hdec : ∀ m, D (m + 1) ⊆ D m := by
    intro m v hv
    refine ⟨⟨hv.1.1, funext fun j => ?_⟩, hv.2⟩
    have hym : y m = fun j => y (m + 1) ((Φ.s m).ι j) := funext fun j => ((hy m).2 j).symm
    rw [hym, ← nF_succ_apply_iota₃_atEveryPrime Φ hNL m v hv.1.1, hv.1.2]
  have hdec' : ∀ M d, D (M + d) ⊆ D M := by
    intro M d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hdec (M + d)).trans ih
  have hcl : ∀ m, IsClosed (D m) := fun m =>
    (isClosed_levelPointStabiliser₃_atEveryPrime Φ hNL (Nat.zero_le m) (y m)).inter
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

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem ncard_ancestors_lt_R_of_free_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (a : Φ.J 0)
    (y : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y) (hF : FreeAtEveryPrime Φ y) (l : ℕ) : ∃ m1, ∀ m, m1 ≤ m →
      {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₇ m x (y m) ∧ Φ.IsAncestor₇ x l x'}.ncard < (Φ.M 0).R := by
  obtain ⟨m1, hm1⟩ := eventually_levelPointStabiliser_le_of_free₂_atEveryPrime Φ hNL a y hy hF l
  refine ⟨m1 + l, fun m hm => ?_⟩
  have hl : l ≤ m := by omega
  have hy1 : y m (Φ.ι0 m a) = 1 := (hy m).1.1
  let F : Finset (Φ.I m) := Finset.univ.filter fun x => Φ.PointTendsTo₇ m x (y m)
  let st0 := levelPointStabiliser₄AtEveryPrime Φ hNL m (y m) 0
  have heq : levelPointStabiliser₄AtEveryPrime Φ hNL m (y m) l = st0 :=
    le_antisymm (fun v hv => ⟨V_le_V_zero_atEveryPrime Φ hNL l hv.1, hv.2⟩) (fun v hv => ⟨hm1 m (by omega) hv, hv.2⟩)
  let q := (Φ.V m).relIndex st0
  have h1 : st0.relIndex (Φ.V 0) * F.card ≤ Φ.n m :=
    (relIndex_mul_card_le_card_orbitClasses₇_atEveryPrime Φ hI hNL hPR hB0 (Nat.zero_le m) a (y m) hy1).trans
      ((Finset.card_le_univ _).trans (by simp))
  have h2 := card_classes_succ_le_R₄_atEveryPrime Φ hB0 m
  have h20 := card_classes_succ_le_R₄_atEveryPrime Φ hB0 0
  have hR := R_sub_one_eq_relIndex_mul₄_atEveryPrime Φ hNL (Nat.zero_le m)
  have hmul : q * st0.relIndex (Φ.V 0) = (Φ.V m).relIndex (Φ.V 0) :=
    Subgroup.relIndex_mul_relIndex _ _ _ (V_le_levelPointStabiliser_atEveryPrime Φ hNL (Nat.zero_le m) (y m)) (levelPointStabiliser_le₄_atEveryPrime Φ hNL m (y m) 0)
  have hq0 : q ≠ 0 := fun h => hR.2 (by rw [← hmul, h, zero_mul])
  have hs0 : st0.relIndex (Φ.V 0) ≠ 0 := fun h => hR.2 (by rw [← hmul, h, mul_zero])
  have hFc : F.card ≤ q * ((Φ.M 0).R - 1) := by
    have h3 : st0.relIndex (Φ.V 0) * F.card ≤ st0.relIndex (Φ.V 0) * (q * ((Φ.M 0).R - 1)) := by
      calc st0.relIndex (Φ.V 0) * F.card ≤ Φ.n m := h1
        _ ≤ (Φ.M m).R - 1 := by omega
        _ = st0.relIndex (Φ.V 0) * (q * ((Φ.M 0).R - 1)) := by rw [hR.1, ← hmul]; ring
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hs0)
  let G := F.image fun x => classAncestor₂AtEveryPrime Φ x l hl
  have hG : q * G.card ≤ F.card := by
    refine Finset.mul_card_image_le_card F q fun b hb => ?_
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hb
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx0
    have ht := relIndex_le_card_sameAncestorClasses₄_atEveryPrime Φ hI hNL hPR (y m) (m - l) l hl (by omega) x0 hx0
    rw [heq] at ht
    refine ht.trans (Finset.card_le_card fun x hx => ?_)
    simp only [sameAncestorClasses₅AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [F, hx.1, hx.2]
  have hsub : {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₇ m x (y m) ∧ Φ.IsAncestor₇ x l x'} ⊆ ↑G := by
    rintro x' ⟨x, hx, ha⟩
    obtain ⟨hl', rfl⟩ := eq_classAncestor_of_anc_atEveryPrime Φ x ha
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, by simp [F, hx], rfl⟩)
  have h4 := Set.ncard_le_ncard hsub (Finset.finite_toSet G)
  rw [Set.ncard_coe_finset] at h4
  have h5 : G.card ≤ (Φ.M 0).R - 1 :=
    Nat.le_of_mul_le_mul_left (hG.trans hFc) (Nat.pos_of_ne_zero hq0)
  omega

theorem orbitCountBound_of_pairsPermute_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) : OrbitCountBoundAtEveryPrime p :=
  fun _ _ _ Φ a => ⟨fun l m hlm n f hf hd => card_orbits_YY_lt_R_atEveryPrime Φ hI hNL hPR hB0 a l m hlm n f hf hd,
    fun l n f hf hd => card_chain_orbits_lt_R₂_atEveryPrime Φ hI hNL hPR hB0 a l n f hf hd,
    fun y hy hF l => ncard_ancestors_lt_R_of_free_atEveryPrime Φ hI hNL hPR hB0 a y hy hF l⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def chainStabiliser₆AtEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (y : ∀ l, Φ.J l → Φ.C 0) : Subgroup X.F := ⨅ l, levelPointStabiliser₄AtEveryPrime Φ hNL l (y l) 0

theorem mem_chainStabiliser₄_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (y : ∀ l, Φ.J l → Φ.C 0) (v : X.F) :
    v ∈ chainStabiliser₆AtEveryPrime Φ hNL y ↔ v ∈ Φ.V 0 ∧ ∀ l, Φ.nF l v (y l) = y l := by
  simp only [chainStabiliser₆AtEveryPrime, Subgroup.mem_iInf, mem_levelPointStabiliser₄_atEveryPrime]
  exact ⟨fun h => ⟨(h 0).1, fun l => (h l).2⟩, fun h l => ⟨h.1, h.2 l⟩⟩

theorem isClosed_chainStabiliser₆_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (y : ∀ l, Φ.J l → Φ.C 0) : IsClosed (chainStabiliser₆AtEveryPrime Φ hNL y : Set X.F) := by
  rw [chainStabiliser₆AtEveryPrime, Subgroup.coe_iInf]
  exact isClosed_iInter fun l => isClosed_levelPointStabiliser₃_atEveryPrime Φ hNL (Nat.zero_le l) (y l)

theorem free_iff_chainStabiliser_eq_bot₆_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (y : ∀ l, Φ.J l → Φ.C 0) : FreeAtEveryPrime Φ y ↔ chainStabiliser₆AtEveryPrime Φ hNL y = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  exact ⟨fun h v hv => h v ((mem_chainStabiliser₄_atEveryPrime Φ hNL y v).mp hv).1 ((mem_chainStabiliser₄_atEveryPrime Φ hNL y v).mp hv).2,
    fun h v hv hy => h v ((mem_chainStabiliser₄_atEveryPrime Φ hNL y v).mpr ⟨hv, hy⟩)⟩

variable (p) in
def limitSubgroupInProcyclicAtEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∃ c : X.F, chainStabiliser₆AtEveryPrime Φ hNL y ≤ Cyc c

variable (p) in
def procyclicLimitSubgroupTrivialAtEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∀ c : X.F, chainStabiliser₆AtEveryPrime Φ hNL y ≤ Cyc c → chainStabiliser₆AtEveryPrime Φ hNL y = ⊥

theorem freeness_of_procyclic_trivial₆_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (hE : limitSubgroupInProcyclicAtEveryPrime p hNL) (hD : procyclicLimitSubgroupTrivialAtEveryPrime p hNL) : FreenessStatementAtEveryPrime p := by
  intro X A hG
  obtain ⟨κ1, h1⟩ := hE X A hG
  obtain ⟨κ2, h2⟩ := hD X A hG
  refine ⟨fun M0 z M => max (κ1 M0 z M) (κ2 M0 z M), fun Φ hB a y hy => ?_⟩
  have hB1 : Φ.Big κ1 := fun l => (le_max_left _ _).trans (hB l)
  have hB2 : Φ.Big κ2 := fun l => (le_max_right _ _).trans (hB l)
  obtain ⟨c, hc⟩ := h1 Φ hB1 a y hy
  exact (free_iff_chainStabiliser_eq_bot₆_atEveryPrime Φ hNL y).mpr (h2 Φ hB2 a y hy c hc)

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem beta_injective₃_atEveryPrime (hI : InAtEveryPrime p) (a b : M.B) (h : z.β a = z.β b) : a = b := by
  have h0 : z.β (a - b) = 0 := by
    have := top_beta_add_atEveryPrime z (a - b) b
    rw [sub_add_cancel, h] at this
    exact right_eq_add.mp this
  obtain ⟨c, hc, hb⟩ := (hI.cl X M z).2.1
  have h1 := hb (a - b)
  rw [h0, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

theorem P_eq_of_apply_eq_add_beta₃_atEveryPrime (hI : InAtEveryPrime p) (x : z.G.CC) (σ : z.G.De) (a : M.B) (h : σ.1 x = x + z.β a) : z.P x σ = a := by
  have ha : z.β a = σ.1 x - x := by rw [h]; ring
  have hs : z.β (z.P x σ) = σ.1 x - x := by
    unfold PtAtEveryPrime.P GF.PP
    exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, ha⟩
  exact beta_injective₃_atEveryPrime z hI _ _ (hs.trans ha.symm)

theorem exists_two_of_levelClasses_atEveryPrime (hI : InAtEveryPrime p) (hM : M.IsFull) (hz : z.Level) (c : ℕ) (hc : c ≠ 0) (x : z.G.CC) (hx : z.Cl x) :
    ∃ k, hasNonzeroMinorPairAtEveryPrime z c k x := by
  obtain ⟨L, x0, F, hL, -, hE, -⟩ := ((hI.cl X M z).2.2.2.2.2.2.2.2 x hx).2.2.2.2
  have hev : z.G.HoldsOnOpenGaussSubgroup fun σ => Eqv z.β x (σ.1 x) := by
    refine ⟨{x0}, fun s hs => ?_, fun σ hσ => (hE σ).mp fun a ha => ?_⟩
    · rw [Finset.mem_singleton.mp hs]
      exact ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩
    · rw [hL.2.2.2.2] at ha
      have hle : Subfield.closure ((z.G.FF : Set z.G.CC) ∪ {x0}) ≤
          RingHom.eqLocusField (σ.1 : z.G.CC →+* z.G.CC) (RingHom.id _) := by
        rw [Subfield.closure_le]
        rintro s (hs | hs)
        · exact σ.2.2 s hs
        · rw [Set.mem_singleton_iff.mp hs]; exact hσ x0 (Finset.mem_singleton_self _)
      exact hle ha
  obtain ⟨σ, τ, ⟨a, ha⟩, ⟨b, hb⟩, hli⟩ := (hI.r1 X M z hM hz x hx).2 _ hev
  rw [P_eq_of_apply_eq_add_beta₃_atEveryPrime z hI x σ a ha, P_eq_of_apply_eq_add_beta₃_atEveryPrime z hI x τ b hb, LinearIndependent.pair_iff] at hli
  obtain ⟨i, j, hij⟩ : ∃ i j, a i * b j - a j * b i ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : a = 0 := funext fun i => by
      have := (hli (b i) (- a i) (funext fun j => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination - h i j)).2
      simpa using this
    exact one_ne_zero (hli 1 0 (by simp [h1])).1
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_prime_left (PadicInt.prime_p (p := p))
    (mul_ne_zero (Nat.cast_ne_zero.mpr hc : (c : ℤ_[p]) ≠ 0) hij)
  exact ⟨k + 1, σ, τ, a, b, ha, hb, i, j, hk⟩

theorem exists_two_uniform_atEveryPrime (hI : InAtEveryPrime p) (hM : M.IsFull) (hz : z.Level) (c : ℕ) (hc : c ≠ 0) :
    ∃ k, ∀ k', k ≤ k' → ∀ x, z.Cl x → hasNonzeroMinorPairAtEveryPrime z c k' x := by
  obtain ⟨XX, hX⟩ := (hI.cl X M z).2.2.2.1
  choose! k hk using fun x hx => exists_two_of_levelClasses_atEveryPrime z hI hM hz c hc x hx
  refine ⟨XX.sup k, fun k' hk' x hx => ?_⟩
  obtain ⟨x0, hx0, e, rfl⟩ := hX.2.2 x hx
  obtain ⟨σ, τ, a, b, ha, hb, i, j, hn⟩ := hk x0 (hX.1 x0 hx0)
  refine ⟨σ, τ, a, b, ?_, ?_, i, j, fun h => hn ((pow_dvd_pow _ ((Finset.le_sup hx0).trans hk')).trans h)⟩
  · rw [map_add, ha, aut_fixes_beta₂_atEveryPrime]; ring
  · rw [map_add, hb, aut_fixes_beta₂_atEveryPrime]; ring

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def clusterOrbitClasses₈AtEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) {m : ℕ} (hm : 0 < m) (y : Φ.J m → Φ.C 0) (x : Φ.I m) : Finset (Φ.I m) :=
  Finset.univ.filter fun x' => Φ.PointTendsTo₇ m x' y ∧ ∃ n ∈ levelPointStabiliser₄AtEveryPrime Φ hNL m y 0,
    Φ.CongruentAtLevel₄ 0 (Φ.clu 0 (classAncestor₂AtEveryPrime Φ x' (0 + 1) hm)) (Φ.clu 0 (classAncestor₂AtEveryPrime Φ x (0 + 1) hm) + (Φ.M 0).ab n)

theorem relIndex_le_card_clusterOrbitClasses₆_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) {m : ℕ} (hlt : 0 < m) (y : Φ.J m → Φ.C 0)
    (x : Φ.I m) (hx : Φ.PointTendsTo₇ m x y) : (Φ.V m).relIndex (levelPointStabiliser₄AtEveryPrime Φ hNL m y 0) ≤ (clusterOrbitClasses₈AtEveryPrime Φ hNL hlt y x).card := by
  choose TT hTT using fun r hr => exists_class_map_over_inl_atEveryPrime Φ hI hPR 0 r hr
  let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V 0 then sameAncestorClasses₅AtEveryPrime Φ y (0 + 1) hlt (TT r hr m x) else ∅
  have hSr : ∀ r (hr : r ∈ Φ.V 0), S r = sameAncestorClasses₅AtEveryPrime Φ y (0 + 1) hlt (TT r hr m x) := fun r hr => dif_pos hr
  have hTa : ∀ r (hr : r ∈ Φ.V 0), classAncestor₂AtEveryPrime Φ (TT r hr m x) (0 + 1) hlt = TT r hr (0 + 1) (classAncestor₂AtEveryPrime Φ x (0 + 1) hlt) :=
    fun r hr => classAncestor_map_atEveryPrime Φ (TT r hr) (fun l hl => ((hTT r hr).1 l hl).2.1) x (m - (0 + 1)) _ (by omega) (by omega) hlt
  have hc : ∀ r (hr : r ∈ Φ.V 0), ∀ x' ∈ S r, Φ.PointTendsTo₇ m x' y ∧
      Φ.CongruentAtLevel₄ 0 (Φ.clu 0 (classAncestor₂AtEveryPrime Φ x' (0 + 1) hlt)) (Φ.clu 0 (classAncestor₂AtEveryPrime Φ x (0 + 1) hlt) + (Φ.M 0).ab r) := by
    intro r hr x' hx'
    rw [hSr r hr] at hx'
    simp only [sameAncestorClasses₅AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    refine ⟨hx'.1, ?_⟩
    rw [hx'.2, hTa r hr]
    exact (hTT r hr).2.2 _
  have key := relIndex_mul_le_card_of_disjoint_cosets (levelPointStabiliser₄AtEveryPrime Φ hNL m y (0 + 1)) (levelPointStabiliser₄AtEveryPrime Φ hNL m y 0) S (clusterOrbitClasses₈AtEveryPrime Φ hNL hlt y x)
    ((Φ.V m).relIndex (levelPointStabiliser₄AtEveryPrime Φ hNL m y (0 + 1)))
    (fun r hr => by
      rw [hSr r hr.1]
      refine relIndex_le_card_sameAncestorClasses₄_atEveryPrime Φ hI hNL hPR y (m - (0 + 1)) (0 + 1) hlt (by omega) _ ?_
      exact Eq.mp (congrArg (fun w => Φ.PointTendsTo₇ m (TT r hr.1 m x) w) hr.2) (((hTT r hr.1).1 m hlt.le).2.2 x y hx))
    (fun r hr x' hx' => by
      simp only [clusterOrbitClasses₈AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hc r hr.1 x' hx').1, r, hr, (hc r hr.1 x' hx').2⟩)
    (fun r hr r' hr' x' h1 h2 =>
      ⟨inv_mul_mem_V_succ_of_dvd_ab_sub_atEveryPrime Φ 0 r r' hr.1 hr'.1 (pow_dvd_sub_of_classFromTower₅_atEveryPrime Φ _ _ _ _ (hc r hr.1 x' h1).2 (hc r' hr'.1 x' h2).2),
        ((levelPointStabiliser₄AtEveryPrime Φ hNL m y 0).mul_mem ((levelPointStabiliser₄AtEveryPrime Φ hNL m y 0).inv_mem hr) hr').2⟩)
  have hm := Subgroup.relIndex_mul_relIndex _ _ _ (V_le_levelPointStabiliser_atEveryPrime Φ hNL hlt y) (levelPointStabiliser_succ_le₄_atEveryPrime Φ hNL m y 0)
  rw [← hm, mul_comm]
  exact key

theorem card_classes_at_le_relIndex_mul₅_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {m : ℕ} (a : Φ.J 0)
    (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) : (Φ.V m).relIndex (levelPointStabiliser₄AtEveryPrime Φ hNL m y 0) ≠ 0 ∧
    (Finset.univ.filter fun x => Φ.PointTendsTo₇ m x y).card ≤ (Φ.V m).relIndex (levelPointStabiliser₄AtEveryPrime Φ hNL m y 0) * ((Φ.M 0).R - 1) := by
  have h1 : _ ≤ Φ.n m := (relIndex_mul_card_le_card_orbitClasses₇_atEveryPrime Φ hI hNL hPR hB0 (Nat.zero_le m) a y hy1).trans
      ((Finset.card_le_univ _).trans (by simp))
  have h2 := card_classes_succ_le_R₄_atEveryPrime Φ hB0 m
  have hR := R_sub_one_eq_relIndex_mul₄_atEveryPrime Φ hNL (Nat.zero_le m)
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ (V_le_levelPointStabiliser_atEveryPrime Φ hNL (Nat.zero_le m) y) (levelPointStabiliser_le₄_atEveryPrime Φ hNL m y 0)
  have hs0 : (levelPointStabiliser₄AtEveryPrime Φ hNL m y 0).relIndex (Φ.V 0) ≠ 0 := fun h => hR.2 (by rw [← hmul, h, mul_zero])
  refine ⟨fun h => hR.2 (by rw [← hmul, h, zero_mul]), Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hs0)⟩
  calc _ ≤ Φ.n m := h1
    _ ≤ (Φ.M m).R - 1 := by omega
    _ = _ := by rw [hR.1, ← hmul]; ring

theorem exists_smul_shift_from_stabiliser_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {m : ℕ} (hm : 0 < m)
    (a : Φ.J 0) (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) (u : ℕ → Φ.I m) (hu : ∀ i, Φ.PointTendsTo₇ m (u i) y)
    (c s : (Φ.M 0).B) (hs : ∀ i, Φ.CongruentAtLevel₄ 0 (Φ.clu 0 (classAncestor₂AtEveryPrime Φ (u i) (0 + 1) hm)) (c + i • s)) :
    ∃ d, 0 < d ∧ d < (Φ.M 0).R ∧ ∃ n ∈ levelPointStabiliser₄AtEveryPrime Φ hNL m y 0, ∃ n' ∈ levelPointStabiliser₄AtEveryPrime Φ hNL m y 0,
      Φ.CongruentAtLevel₄ 0 (d • s) ((Φ.M 0).ab n - (Φ.M 0).ab n') := by
  by_contra hne
  have key : ∀ i j : ℕ, i < j → j < (Φ.M 0).R → ∀ x, x ∈ clusterOrbitClasses₈AtEveryPrime Φ hNL hm y (u i) → x ∈ clusterOrbitClasses₈AtEveryPrime Φ hNL hm y (u j) →
      False := by
    intro i j hij hj x h1 h2
    simp only [clusterOrbitClasses₈AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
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
  have hdisj : (↑(Finset.range (Φ.M 0).R) : Set ℕ).PairwiseDisjoint fun i => clusterOrbitClasses₈AtEveryPrime Φ hNL hm y (u i) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h (by simpa using hj) x h1 h2
    · exact key j i h (by simpa using hi) x h2 h1
  obtain ⟨hq, hF⟩ := card_classes_at_le_relIndex_mul₅_atEveryPrime Φ hI hNL hPR hB0 a y hy1
  have h0 := card_classes_succ_le_R₄_atEveryPrime Φ hB0 0
  have h3 : (Φ.V m).relIndex (levelPointStabiliser₄AtEveryPrime Φ hNL m y 0) * (Φ.M 0).R ≤
      (Φ.V m).relIndex (levelPointStabiliser₄AtEveryPrime Φ hNL m y 0) * ((Φ.M 0).R - 1) :=
    calc _ = ∑ _i ∈ Finset.range (Φ.M 0).R, (Φ.V m).relIndex (levelPointStabiliser₄AtEveryPrime Φ hNL m y 0) := by simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range (Φ.M 0).R, (clusterOrbitClasses₈AtEveryPrime Φ hNL hm y (u i)).card :=
        Finset.sum_le_sum fun i _ => relIndex_le_card_clusterOrbitClasses₆_atEveryPrime Φ hI hNL hPR hm y _ (hu i)
      _ = _ := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ x hx => by
          simp only [clusterOrbitClasses₈AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.1)
      _ ≤ _ := hF
  have := Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hq)
  omega

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cn

end
