import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.StabiliserNeighbourhood
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FreenessReduction


namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def coordinateAutActionAtEveryPrime (σ : (Φ.z 0).G.De) {l : ℕ} (y : Φ.J l → Φ.C 0) : Φ.J l → Φ.C 0 := fun j => σ.1 (y j)

theorem coordinateAutAction_mul_atEveryPrime (σ τ : (Φ.z 0).G.De) {l : ℕ} (y : Φ.J l → Φ.C 0) :
    coordinateAutActionAtEveryPrime Φ (σ * τ) y = coordinateAutActionAtEveryPrime Φ σ (coordinateAutActionAtEveryPrime Φ τ y) := rfl

theorem coordinateAutAction_injective_atEveryPrime (σ : (Φ.z 0).G.De) {l : ℕ} (y y' : Φ.J l → Φ.C 0) (h : coordinateAutActionAtEveryPrime Φ σ y = coordinateAutActionAtEveryPrime Φ σ y') :
    y = y' := funext fun j => σ.1.injective (congrFun h j)

theorem coordinateAutAction_level_action_comm_atEveryPrime (σ : (Φ.z 0).G.De) (l : ℕ) (v : X.F) (y : Φ.J l → Φ.C 0) :
    coordinateAutActionAtEveryPrime Φ σ (Φ.nF l v y) = Φ.nF l v (coordinateAutActionAtEveryPrime Φ σ y) := by
  funext j
  simp only [coordinateAutActionAtEveryPrime, ScAtEveryPrime.nF, ScAtEveryPrime.nv, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, fix_io]

theorem coordinateAutAction_mem_limit_points_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) (σ : (Φ.z 0).G.De) (a : Φ.J 0) (l : ℕ)
    (y : Φ.J l → Φ.C 0) (hy : y ∈ Φ.LimitsOfVisiblePoints a l) : coordinateAutActionAtEveryPrime Φ σ y ∈ Φ.LimitsOfVisiblePoints a l := by
  obtain ⟨h1, -, -, -, h5, -⟩ := (hYY X A hG Φ a l).2 y hy
  have h := h1 (SemidirectProduct.inl 1) (by rw [map_one]; exact Φ.E0.one_mem) (Φ.C 0) y (RingHom.id _)
    (σ.1 : Φ.C 0 →+* Φ.C 0) (fun _ => rfl) (fun _ => rfl) (fun s => fix_io _ σ _) (by
      have := congrArg σ.1 h5
      simp only [map_sum, map_mul, fix_θ, map_zero] at this
      exact this)
  have e := level_action_one_atEveryPrime Φ hNL l (coordinateAutActionAtEveryPrime Φ σ y)
  exact Eq.mp (congrArg (· ∈ Φ.LimitsOfVisiblePoints a l) e) h

theorem coordinateAutAction_chain_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) (σ : (Φ.z 0).G.De) (a : Φ.J 0)
    (y : ∀ l, Φ.J l → Φ.C 0) (hy : Φ.Chain a y) : Φ.Chain a fun l => coordinateAutActionAtEveryPrime Φ σ (y l) :=
  fun l => ⟨coordinateAutAction_mem_limit_points_atEveryPrime Φ hNL hYY hG σ a l _ (hy l).1, fun j => congrArg σ.1 ((hy l).2 j)⟩

theorem exists_coordinateAutAction_pow_eq_level_action_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p)
    (hG : G0AtEveryPrime X) (σ : (Φ.z 0).G.De) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0) (hy : Φ.Chain a y) :
    ∃ d, 0 < d ∧ d < (Φ.M 0).R ∧ ∃ w ∈ Φ.V 0, ∀ l, coordinateAutActionAtEveryPrime Φ (σ ^ d) (y l) = Φ.nF l w (y l) := by
  by_contra hne
  have key : ∀ i j : ℕ, i < j → j < (Φ.M 0).R → ∀ v ∈ Φ.V 0,
      (∀ l, coordinateAutActionAtEveryPrime Φ (σ ^ j) (y l) = Φ.nF l v (coordinateAutActionAtEveryPrime Φ (σ ^ i) (y l))) → False := by
    intro i j hij hj v hv h
    refine hne ⟨j - i, by omega, by omega, v, hv, fun l => coordinateAutAction_injective_atEveryPrime Φ (σ ^ i) _ _ ?_⟩
    rw [← coordinateAutAction_mul_atEveryPrime, ← pow_add, coordinateAutAction_level_action_comm_atEveryPrime, ← h l]
    congr 2
    omega
  refine lt_irrefl _ (inequivalent_chains_card_lt_atEveryPrime Φ hI hNL hPR hB0 a 0 (Φ.M 0).R (fun i l => coordinateAutActionAtEveryPrime Φ (σ ^ (i : ℕ)) (y l))
    (fun i => coordinateAutAction_chain_atEveryPrime Φ hNL hYY hG _ a y hy) fun i j v hv h => ?_)
  rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
  · exact (key i j h1 j.2 v hv h).elim
  · exact Fin.ext h1
  · exact (key j i h1 i.2 v⁻¹ (inv_mem hv) fun l => (level_action_inv_atEveryPrime Φ hNL l v hv _ _ (h l).symm).symm).elim

theorem conj_mem_chainStabiliser₅_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (σ : (Φ.z 0).G.De) (y : ∀ l, Φ.J l → Φ.C 0) (w : X.F) (hw : w ∈ Φ.V 0)
    (h : ∀ l, coordinateAutActionAtEveryPrime Φ σ (y l) = Φ.nF l w (y l)) (n : X.F) (hn : n ∈ chainStabiliser₅AtEveryPrime Φ hNL y) :
    w * n * w⁻¹ ∈ chainStabiliser₅AtEveryPrime Φ hNL y ∧ w⁻¹ * n * w ∈ chainStabiliser₅AtEveryPrime Φ hNL y := by
  rw [mem_chainStabiliser_iff₂_atEveryPrime] at hn
  rw [mem_chainStabiliser_iff₂_atEveryPrime, mem_chainStabiliser_iff₂_atEveryPrime]
  have hi := inv_mem hw
  refine ⟨⟨mul_mem (mul_mem hw hn.1) hi, fun l => coordinateAutAction_injective_atEveryPrime Φ σ _ _ ?_⟩,
    ⟨mul_mem (mul_mem hi hn.1) hw, fun l => ?_⟩⟩
  · rw [coordinateAutAction_level_action_comm_atEveryPrime, h l, ← level_action_mul_atEveryPrime Φ hNL l _ _ (mul_mem (mul_mem hw hn.1) hi) hw, inv_mul_cancel_right,
      level_action_mul_atEveryPrime Φ hNL l _ _ hw hn.1, hn.2 l]
  · rw [level_action_mul_atEveryPrime Φ hNL l _ _ (mul_mem hi hn.1) hw, ← h l, level_action_mul_atEveryPrime Φ hNL l _ _ hi hn.1, ← coordinateAutAction_level_action_comm_atEveryPrime, hn.2 l]
    exact level_action_inv_atEveryPrime Φ hNL l w hw _ _ (h l).symm

theorem pointStabiliser_subset_of_open_nhd_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (a : Φ.J 0) (y : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y) (W : Set X.F)
    (hW : IsOpen W) (hN : ∀ v ∈ chainStabiliser₅AtEveryPrime Φ hNL y, v ∈ W) :
    ∃ m, 1 ≤ m ∧ ∀ v ∈ pointStabiliserAtEveryPrime Φ hNL m (y m) 0, v ∈ W := by
  let D : ℕ → Set X.F := fun m => (pointStabiliserAtEveryPrime Φ hNL m (y m) 0 : Set X.F) ∩ Wᶜ
  have hdec : ∀ m, D (m + 1) ⊆ D m := by
    intro m v hv
    refine ⟨⟨hv.1.1, funext fun j => ?_⟩, hv.2⟩
    have hym : y m = fun j => y (m + 1) ((Φ.s m).ι j) := funext fun j => ((hy m).2 j).symm
    rw [hym, ← level_action_restrict_atEveryPrime Φ hNL m v hv.1.1, hv.1.2]
  have hcl : ∀ m, IsClosed (D m) := fun m => (isClosed_pointStabiliser_atEveryPrime Φ hNL (Nat.zero_le m) (y m)).inter hW.isClosed_compl
  by_contra hne
  have hne' : ∀ m, (D m).Nonempty := by
    intro m
    by_contra h0
    exact hne ⟨m + 1, by omega, fun v hv => by_contra fun hv' => h0 ⟨v, hdec m ⟨hv, hv'⟩⟩⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hdec hne'
    ((hcl 0).isCompact) hcl
  rw [Set.mem_iInter] at hv
  exact (hv 0).2 (hN v ((mem_chainStabiliser_iff₂_atEveryPrime Φ hNL y v).mpr ⟨(hv 0).1.1, fun m => (hv m).1.2⟩))

end

end AbsoluteGrothendieck.LevelTower.Cn
