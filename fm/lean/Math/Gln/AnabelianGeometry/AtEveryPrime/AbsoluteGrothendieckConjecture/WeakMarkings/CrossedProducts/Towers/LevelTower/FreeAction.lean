import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.FreeAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ClusterShift


section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def coordinateGaloisActionAtEveryPrime (σ : (Φ.z 0).G.De) {l : ℕ} (y : Φ.J l → Φ.C 0) : Φ.J l → Φ.C 0 := fun j => σ.1 (y j)

theorem coordinateGaloisAction_mul_atEveryPrime (σ τ : (Φ.z 0).G.De) {l : ℕ} (y : Φ.J l → Φ.C 0) :
    coordinateGaloisActionAtEveryPrime Φ (σ * τ) y = coordinateGaloisActionAtEveryPrime Φ σ (coordinateGaloisActionAtEveryPrime Φ τ y) := rfl

theorem coordinateGaloisAction_injective_atEveryPrime (σ : (Φ.z 0).G.De) {l : ℕ} (y y' : Φ.J l → Φ.C 0) (h : coordinateGaloisActionAtEveryPrime Φ σ y = coordinateGaloisActionAtEveryPrime Φ σ y') :
    y = y' := funext fun j => σ.1.injective (congrFun h j)

theorem coordinateGaloisAction_levelAction_atEveryPrime (σ : (Φ.z 0).G.De) (l : ℕ) (v : X.F) (y : Φ.J l → Φ.C 0) :
    coordinateGaloisActionAtEveryPrime Φ σ (Φ.nF l v y) = Φ.nF l v (coordinateGaloisActionAtEveryPrime Φ σ y) := by
  funext j
  simp only [coordinateGaloisActionAtEveryPrime, ScAtEveryPrime.nF, ScAtEveryPrime.nv, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, fix_io]

theorem coordinateGaloisAction_mem_limit_points_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) (σ : (Φ.z 0).G.De) (a : Φ.J 0) (l : ℕ)
    (y : Φ.J l → Φ.C 0) (hy : y ∈ Φ.VisiblePointLimits₂ a l) : coordinateGaloisActionAtEveryPrime Φ σ y ∈ Φ.VisiblePointLimits₂ a l := by
  obtain ⟨h1, -, -, -, h5, -⟩ := (hYY X A hG Φ a l).2 y hy
  have h := h1 (CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl 1) (by rw [map_one]; exact Φ.E0.one_mem) (Φ.C 0) y (RingHom.id _)
    (σ.1 : Φ.C 0 →+* Φ.C 0) (fun _ => rfl) (fun _ => rfl) (fun s => fix_io _ σ _) (by
      have := congrArg σ.1 h5
      simp only [map_sum, map_mul, fix_θ, map_zero] at this
      exact this)
  have e := levelAction_one₄_atEveryPrime Φ hNL l (coordinateGaloisActionAtEveryPrime Φ σ y)
  exact Eq.mp (congrArg (· ∈ Φ.VisiblePointLimits₂ a l) e) h

theorem chain_coordinateGaloisAction_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) (σ : (Φ.z 0).G.De) (a : Φ.J 0)
    (y : ∀ l, Φ.J l → Φ.C 0) (hy : Φ.Chain a y) : Φ.Chain a fun l => coordinateGaloisActionAtEveryPrime Φ σ (y l) :=
  fun l => ⟨coordinateGaloisAction_mem_limit_points_atEveryPrime Φ hNL hYY hG σ a l _ (hy l).1, fun j => congrArg σ.1 ((hy l).2 j)⟩

theorem exists_pow_coordinateGaloisAction_eq_levelAction_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p)
    (hG : G0AtEveryPrime X) (σ : (Φ.z 0).G.De) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0) (hy : Φ.Chain a y) :
    ∃ d, 0 < d ∧ d < (Φ.M 0).R ∧ ∃ w ∈ Φ.V 0, ∀ l, coordinateGaloisActionAtEveryPrime Φ (σ ^ d) (y l) = Φ.nF l w (y l) := by
  by_contra hne
  have key : ∀ i j : ℕ, i < j → j < (Φ.M 0).R → ∀ v ∈ Φ.V 0,
      (∀ l, coordinateGaloisActionAtEveryPrime Φ (σ ^ j) (y l) = Φ.nF l v (coordinateGaloisActionAtEveryPrime Φ (σ ^ i) (y l))) → False := by
    intro i j hij hj v hv h
    refine hne ⟨j - i, by omega, by omega, v, hv, fun l => coordinateGaloisAction_injective_atEveryPrime Φ (σ ^ i) _ _ ?_⟩
    rw [← coordinateGaloisAction_mul_atEveryPrime, ← pow_add, coordinateGaloisAction_levelAction_atEveryPrime, ← h l]
    congr 2
    omega
  refine lt_irrefl _ (card_chain_orbits_lt_rank₄_atEveryPrime Φ hI hNL hPR hB0 a 0 (Φ.M 0).R (fun i l => coordinateGaloisActionAtEveryPrime Φ (σ ^ (i : ℕ)) (y l))
    (fun i => chain_coordinateGaloisAction_atEveryPrime Φ hNL hYY hG _ a y hy) fun i j v hv h => ?_)
  rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
  · exact (key i j h1 j.2 v hv h).elim
  · exact Fin.ext h1
  · exact (key j i h1 i.2 v⁻¹ (inv_mem hv) fun l => (levelAction_inv_atEveryPrime Φ hNL l v hv _ _ (h l).symm).symm).elim

theorem conj_mem_chainStabiliser₄_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (σ : (Φ.z 0).G.De) (y : ∀ l, Φ.J l → Φ.C 0) (w : X.F) (hw : w ∈ Φ.V 0)
    (h : ∀ l, coordinateGaloisActionAtEveryPrime Φ σ (y l) = Φ.nF l w (y l)) (n : X.F) (hn : n ∈ chainStabiliser₄AtEveryPrime Φ hNL y) :
    w * n * w⁻¹ ∈ chainStabiliser₄AtEveryPrime Φ hNL y ∧ w⁻¹ * n * w ∈ chainStabiliser₄AtEveryPrime Φ hNL y := by
  rw [mem_chainStabiliser₃_atEveryPrime] at hn
  rw [mem_chainStabiliser₃_atEveryPrime, mem_chainStabiliser₃_atEveryPrime]
  have hi := inv_mem hw
  refine ⟨⟨mul_mem (mul_mem hw hn.1) hi, fun l => coordinateGaloisAction_injective_atEveryPrime Φ σ _ _ ?_⟩,
    ⟨mul_mem (mul_mem hi hn.1) hw, fun l => ?_⟩⟩
  · rw [coordinateGaloisAction_levelAction_atEveryPrime, h l, ← levelAction_mul₄_atEveryPrime Φ hNL l _ _ (mul_mem (mul_mem hw hn.1) hi) hw, inv_mul_cancel_right,
      levelAction_mul₄_atEveryPrime Φ hNL l _ _ hw hn.1, hn.2 l]
  · rw [levelAction_mul₄_atEveryPrime Φ hNL l _ _ (mul_mem hi hn.1) hw, ← h l, levelAction_mul₄_atEveryPrime Φ hNL l _ _ hi hn.1, ← coordinateGaloisAction_levelAction_atEveryPrime, hn.2 l]
    exact levelAction_inv_atEveryPrime Φ hNL l w hw _ _ (h l).symm

theorem levelPointStabiliser_subset_nhds_chainStabiliser_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (a : Φ.J 0) (y : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y) (W : Set X.F)
    (hW : IsOpen W) (hN : ∀ v ∈ chainStabiliser₄AtEveryPrime Φ hNL y, v ∈ W) :
    ∃ m, 1 ≤ m ∧ ∀ v ∈ levelPointStabiliser₃AtEveryPrime Φ hNL m (y m) 0, v ∈ W := by
  let D : ℕ → Set X.F := fun m => (levelPointStabiliser₃AtEveryPrime Φ hNL m (y m) 0 : Set X.F) ∩ Wᶜ
  have hdec : ∀ m, D (m + 1) ⊆ D m := by
    intro m v hv
    refine ⟨⟨hv.1.1, funext fun j => ?_⟩, hv.2⟩
    have hym : y m = fun j => y (m + 1) ((Φ.s m).ι j) := funext fun j => ((hy m).2 j).symm
    rw [hym, ← levelAction_succ_restrict₃_atEveryPrime Φ hNL m v hv.1.1, hv.1.2]
  have hcl : ∀ m, IsClosed (D m) := fun m => (isClosed_levelPointStabiliser₂_atEveryPrime Φ hNL (Nat.zero_le m) (y m)).inter hW.isClosed_compl
  by_contra hne
  have hne' : ∀ m, (D m).Nonempty := by
    intro m
    by_contra h0
    exact hne ⟨m + 1, by omega, fun v hv => by_contra fun hv' => h0 ⟨v, hdec m ⟨hv, hv'⟩⟩⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hdec hne'
    ((hcl 0).isCompact) hcl
  rw [Set.mem_iInter] at hv
  exact (hv 0).2 (hN v ((mem_chainStabiliser₃_atEveryPrime Φ hNL y v).mpr ⟨(hv 0).1.1, fun m => (hv m).1.2⟩))

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem approximant_zero_beta_atEveryPrime (t : ℕ) (b : (Φ.M 0).B) : (Φ.zt t 0).β b = (Φ.z 0).β b := by
  show ∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (form ((p : ℂ_[p]) ^ Φ.e t 0 j • (Φ.z 0).c j) b) =
    ∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (form ((Φ.z 0).c j) b)
  simp only [Φ.e0, pow_zero, one_smul]

theorem exists_iterates_cluster_shift₅_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) {m : ℕ} (hm : 0 < m) (y : Φ.J m → Φ.C 0)
    (x : Φ.I m) (hx : Φ.PointTendsTo₅ m x y) (δ : (Φ.z 0).G.De) (w : X.F) (hw : w ∈ Φ.V 0)
    (h : coordinateGaloisActionAtEveryPrime Φ δ y = Φ.nF m w y) (b : (Φ.M 0).B)
    (hb : δ.1 (Φ.x0 (ancestorAtLevel₃AtEveryPrime Φ x 0 hm.le)) = Φ.x0 (ancestorAtLevel₃AtEveryPrime Φ x 0 hm.le) + (Φ.z 0).β b) :
    ∃ u : ℕ → Φ.I m, (∀ i, Φ.PointTendsTo₅ m (u i) y) ∧ ∀ i, Φ.CongruentAtLevel₂ 0 (Φ.clu 0 (ancestorAtLevel₃AtEveryPrime Φ (u i) (0 + 1) hm))
      (Φ.clu 0 (ancestorAtLevel₃AtEveryPrime Φ x (0 + 1) hm) + i • (b + (Φ.M 0).ab w⁻¹)) := by
  obtain ⟨T, h1, h2⟩ := hPR X A Φ 0 w⁻¹ (inv_mem hw) fun _ => δ
  have hb' : ∀ t, δ.1 (Φ.rep 0 (ancestorAtLevel₃AtEveryPrime Φ x 0 hm.le) t) =
      Φ.rep 0 (ancestorAtLevel₃AtEveryPrime Φ x 0 hm.le) t + (show Φ.C 0 from (Φ.zt t 0).β b) := fun t => by
    rw [Φ.rep0, approximant_zero_beta_atEveryPrime]; exact hb
  obtain ⟨h3, h4⟩ := h2 (ancestorAtLevel₃AtEveryPrime Φ x 0 hm.le) b (Filter.Eventually.of_forall fun t => ⟨⟨b, hb' t⟩, fun i => by
    have e := congrFun (period_eq_of_apply_eq_add_atEveryPrime (Φ.zt t 0) hI (Φ.rep 0 (ancestorAtLevel₃AtEveryPrime Φ x 0 hm.le) t) δ b (hb' t)) i
    exact Eq.mpr (congrArg (fun z => (p : ℤ_[p]) ^ Φ.k 0 ∣ z - b i) e) (by simp)⟩)
  have hTa : ∀ (x' : Φ.I m) j (hj : j ≤ m), ancestorAtLevel₃AtEveryPrime Φ (T m x') j hj = T j (ancestorAtLevel₃AtEveryPrime Φ x' j hj) := fun x' j hj =>
    ancestorAtLevel_map₃_atEveryPrime Φ (i := 0) T (fun l hl => (h1 l hl).2.1) x' (m - j) j (by omega) (Nat.zero_le _) hj
  have key : ∀ i : ℕ, Φ.PointTendsTo₅ m ((T m)^[i] x) y ∧ ancestorAtLevel₃AtEveryPrime Φ ((T m)^[i] x) 0 hm.le = ancestorAtLevel₃AtEveryPrime Φ x 0 hm.le ∧
      Φ.CongruentAtLevel₂ 0 (Φ.clu 0 (ancestorAtLevel₃AtEveryPrime Φ ((T m)^[i] x) (0 + 1) hm))
        (Φ.clu 0 (ancestorAtLevel₃AtEveryPrime Φ x (0 + 1) hm) + i • (b + (Φ.M 0).ab w⁻¹)) := by
    intro i
    induction i with
    | zero => exact ⟨hx, rfl, fun k => by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, by rw [hTa, ih.2.1, h3], fun k => ?_⟩
      · have e := (h1 m (Nat.zero_le _)).2.2 _ y (coordinateGaloisActionAtEveryPrime Φ δ y) ih.1 (Filter.Eventually.of_forall fun t j => rfl)
        exact Eq.mp (congrArg (fun z => Φ.PointTendsTo₅ m (T m ((T m)^[i] x)) z) (levelAction_inv_atEveryPrime Φ hNL m w hw y _ h.symm)) e
      · have e := h4 (ancestorAtLevel₃AtEveryPrime Φ ((T m)^[i] x) (0 + 1) hm) (by rw [← ancestorAtLevel_of_lt₂_atEveryPrime Φ _ 0 hm]; exact ih.2.1) k
        rw [hTa]
        have := dvd_add e (ih.2.2 k)
        convert this using 1
        simp only [Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
        push_cast
        ring
  exact ⟨fun i => (T m)^[i] x, fun i => (key i).1, fun i => (key i).2.2⟩

theorem procyclicLimitSubgroupTrivial_of_cocycle_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) :
    procyclicLimitSubgroupTrivialAtEveryPrime p hNL := by
  intro X A hG
  refine ⟨fun M0 z0 _ => Classical.epsilon fun k => ∀ k', k ≤ k' → ∀ x, z0.Cl x →
    hasNonzeroMinorPairAtEveryPrime z0 (M0.R.factorial ^ 4) k' x, fun Φ hB a y hy c hc => ?_⟩
  have hk := Classical.epsilon_spec (eventually_cluster_shift_uniform_atEveryPrime (Φ.z 0) hI (Φ.full 0) Φ.lev0 ((Φ.M 0).R.factorial ^ 4)
    (pow_ne_zero _ (Nat.factorial_ne_zero _))) (Φ.k 0) (hB 0)
  by_contra h1
  obtain ⟨c0, hN0, hc0⟩ := chainCount_norm hI.gi ⟨X.hyp.1.2.2.1, Or.inr ⟨_, _, _, _, _, X.hyp.2.1⟩⟩ _ c hc h1
  have hop : ∀ l, IsOpen (Φ.V l : Set X.F) := fun l => (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.1
  obtain ⟨β, hβ⟩ := chainCount_line (Φ.V 0) (hop 0) (Φ.M 0).ab (isHom_abelianisation_coord_atEveryPrime Φ 0) c0
  obtain ⟨m, hm, hnear⟩ := levelPointStabiliser_subset_nhds_chainStabiliser_atEveryPrime Φ hNL a y hy (⋃ n ∈ chainStabiliser₄AtEveryPrime Φ hNL y, {v | n⁻¹ * v ∈ Φ.V (0 + 1)})
    (isOpen_biUnion fun n _ => (hop (0 + 1)).preimage (continuous_const.mul continuous_id))
    fun v hv => Set.mem_biUnion hv (by simp)
  have hst : ∀ n ∈ levelPointStabiliser₃AtEveryPrime Φ hNL m (y m) 0, ∃ t : ℤ_[p], ∀ i, (p : ℤ_[p]) ^ Φ.k 0 ∣ (Φ.M 0).ab n i - t * β i := by
    intro n hn
    obtain ⟨n0, hn0, hv⟩ := Set.mem_iUnion₂.mp (hnear n hn)
    have hn00 := ((mem_chainStabiliser₃_atEveryPrime Φ hNL y n0).mp hn0).1
    obtain ⟨t, ht⟩ := hβ n0 hn00 (hN0 hn0)
    obtain ⟨hv0, hv1⟩ := ((Φ.s 0).hV _).mp hv
    refine ⟨t, fun i => ?_⟩
    have e := (isHom_abelianisation_coord_atEveryPrime Φ 0 i).2 n0 hn00 _ hv0
    simp only [mul_inv_cancel_left, ht, Pi.smul_apply, smul_eq_mul] at e
    rw [e, add_sub_cancel_left]
    exact hv1 i
  obtain ⟨x, -, hx⟩ := (hy m).1.2
  have hcl : (Φ.z 0).Cl (Φ.x0 (ancestorAtLevel₃AtEveryPrime Φ x 0 (Nat.zero_le m))) :=
    (hB0 X A Φ).2.2.2.2.1.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have one : ∀ (σ : (Φ.z 0).G.De) (b : (Φ.M 0).B), σ.1 (Φ.x0 (ancestorAtLevel₃AtEveryPrime Φ x 0 (Nat.zero_le m))) =
      Φ.x0 (ancestorAtLevel₃AtEveryPrime Φ x 0 (Nat.zero_le m)) + (Φ.z 0).β b → ∃ (e : ℕ) (t : ℤ_[p]), e ∣ (Φ.M 0).R.factorial ^ 2 ∧
      ∀ i, (p : ℤ_[p]) ^ Φ.k 0 ∣ e * b i - t * β i := by
    intro σ b hb
    obtain ⟨d, hd0, hd, w, hw, hσ⟩ := exists_pow_coordinateGaloisAction_eq_levelAction_atEveryPrime Φ hI hNL hPR hB0 hYY hG σ a y hy
    have hwc : w ∈ Cyc c0 := hc0 w (conj_mem_chainStabiliser₄_atEveryPrime Φ hNL _ y w hw hσ)
    obtain ⟨t0, ht0⟩ := hβ w⁻¹ (inv_mem hw) (inv_mem hwc)
    obtain ⟨u, hu, hs⟩ := exists_iterates_cluster_shift₅_atEveryPrime Φ hI hNL hPR hm (y m) x hx (σ ^ d) w hw (hσ m) (d • b)
      (aut_pow_apply_eq_add_beta_nsmul_atEveryPrime (Φ.z 0) _ σ b hb d)
    obtain ⟨d', hd0', hd', n, hn, n', hn', hcg⟩ := smul_shift_from_stabiliser_atEveryPrime Φ hI hNL hPR hB0 hm a (y m) (hy m).1.1 u hu _ _ hs
    obtain ⟨t, ht⟩ := hst n hn
    obtain ⟨t', ht'⟩ := hst n' hn'
    refine ⟨d' * d, t - t' - d' * t0, ?_, fun i => ?_⟩
    · rw [sq]
      exact mul_dvd_mul (Nat.dvd_factorial hd0' hd'.le) (Nat.dvd_factorial hd0 hd.le)
    · have := dvd_sub (dvd_add (hcg i) (ht i)) (ht' i)
      convert this using 1
      simp only [ht0, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨σ, τ, b, b', hb, hb', i, j, hn⟩ := hk _ hcl
  obtain ⟨e, t, he, ht⟩ := one σ b hb
  obtain ⟨e', t', he', ht'⟩ := one τ b' hb'
  exact hn (chainCount_minor b b' β t t' (by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact mul_dvd_mul he he') ht ht' i j)

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem freeness_of_limitSubgroupInProcyclic₆_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p)
    (hE : limitSubgroupInProcyclicAtEveryPrime p hNL) : FreenessStatementAtEveryPrime p :=
  freeness_of_procyclic_trivial₄_atEveryPrime hNL hE (procyclicLimitSubgroupTrivial_of_cocycle_atEveryPrime hI hNL hPR hB0 hYY)

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end
