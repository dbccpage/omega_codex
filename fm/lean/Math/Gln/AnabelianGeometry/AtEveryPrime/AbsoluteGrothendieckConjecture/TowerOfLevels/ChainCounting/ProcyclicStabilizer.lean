import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.ProcyclicStabilizer
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.StabilizerNeighborhood
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.NonzeroMinor
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.ClusterShift


namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem zt_zero_beta₂_atEveryPrime (t : ℕ) (b : (Φ.M 0).B) : (Φ.zt t 0).β b = (Φ.z 0).β b := by
  show ∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (form ((p : ℂ_[p]) ^ Φ.e t 0 j • (Φ.z 0).c j) b) =
    ∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (form ((Φ.z 0).c j) b)
  simp only [Φ.e0, pow_zero, one_smul]

theorem exists_iterates_cluster_shift₆_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) {m : ℕ} (hm : 0 < m) (y : Φ.J m → Φ.C 0)
    (x : Φ.I m) (hx : Φ.PointTendsTo₆ m x y) (δ : (Φ.z 0).G.De) (w : X.F) (hw : w ∈ Φ.V 0)
    (h : coordinateAction₄AtEveryPrime Φ δ y = Φ.nF m w y) (b : (Φ.M 0).B)
    (hb : δ.1 (Φ.x0 (ancestorAtLevel₄AtEveryPrime Φ x 0 hm.le)) = Φ.x0 (ancestorAtLevel₄AtEveryPrime Φ x 0 hm.le) + (Φ.z 0).β b) :
    ∃ u : ℕ → Φ.I m, (∀ i, Φ.PointTendsTo₆ m (u i) y) ∧ ∀ i, Φ.CongruentAtLevel₃ 0 (Φ.clu 0 (ancestorAtLevel₄AtEveryPrime Φ (u i) (0 + 1) hm))
      (Φ.clu 0 (ancestorAtLevel₄AtEveryPrime Φ x (0 + 1) hm) + i • (b + (Φ.M 0).ab w⁻¹)) := by
  obtain ⟨T, h1, h2⟩ := hPR X A Φ 0 w⁻¹ (inv_mem hw) fun _ => δ
  have hb' : ∀ t, δ.1 (Φ.rep 0 (ancestorAtLevel₄AtEveryPrime Φ x 0 hm.le) t) =
      Φ.rep 0 (ancestorAtLevel₄AtEveryPrime Φ x 0 hm.le) t + (show Φ.C 0 from (Φ.zt t 0).β b) := fun t => by
    rw [Φ.rep0, zt_zero_beta₂_atEveryPrime]; exact hb
  obtain ⟨h3, h4⟩ := h2 (ancestorAtLevel₄AtEveryPrime Φ x 0 hm.le) b (Filter.Eventually.of_forall fun t => ⟨⟨b, hb' t⟩, fun i => by
    have e := congrFun (P_eq_of_apply_eq_add_beta₂_atEveryPrime (Φ.zt t 0) hI (Φ.rep 0 (ancestorAtLevel₄AtEveryPrime Φ x 0 hm.le) t) δ b (hb' t)) i
    exact Eq.mpr (congrArg (fun z => (p : ℤ_[p]) ^ Φ.k 0 ∣ z - b i) e) (by simp)⟩)
  have hTa : ∀ (x' : Φ.I m) j (hj : j ≤ m), ancestorAtLevel₄AtEveryPrime Φ (T m x') j hj = T j (ancestorAtLevel₄AtEveryPrime Φ x' j hj) := fun x' j hj =>
    ancestor_map_comm_atEveryPrime Φ (i := 0) T (fun l hl => (h1 l hl).2.1) x' (m - j) j (by omega) (Nat.zero_le _) hj
  have key : ∀ i : ℕ, Φ.PointTendsTo₆ m ((T m)^[i] x) y ∧ ancestorAtLevel₄AtEveryPrime Φ ((T m)^[i] x) 0 hm.le = ancestorAtLevel₄AtEveryPrime Φ x 0 hm.le ∧
      Φ.CongruentAtLevel₃ 0 (Φ.clu 0 (ancestorAtLevel₄AtEveryPrime Φ ((T m)^[i] x) (0 + 1) hm))
        (Φ.clu 0 (ancestorAtLevel₄AtEveryPrime Φ x (0 + 1) hm) + i • (b + (Φ.M 0).ab w⁻¹)) := by
    intro i
    induction i with
    | zero => exact ⟨hx, rfl, fun k => by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, by rw [hTa, ih.2.1, h3], fun k => ?_⟩
      · have e := (h1 m (Nat.zero_le _)).2.2 _ y (coordinateAction₄AtEveryPrime Φ δ y) ih.1 (Filter.Eventually.of_forall fun t j => rfl)
        exact Eq.mp (congrArg (fun z => Φ.PointTendsTo₆ m (T m ((T m)^[i] x)) z) (nF_inv_of_eq_atEveryPrime Φ hNL m w hw y _ h.symm)) e
      · have e := h4 (ancestorAtLevel₄AtEveryPrime Φ ((T m)^[i] x) (0 + 1) hm) (by rw [← ancestor_eq_parent_ancestor_succ_atEveryPrime Φ _ 0 hm]; exact ih.2.1) k
        rw [hTa]
        have := dvd_add e (ih.2.2 k)
        convert this using 1
        simp only [Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
        push_cast
        ring
  exact ⟨fun i => (T m)^[i] x, fun i => (key i).1, fun i => (key i).2.2⟩

theorem procyclicLimitSubgroupTrivial_of_limitPointProperties₃_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) :
    procyclicLimitSubgroupTrivialAtEveryPrime p hNL := by
  intro X A hG
  refine ⟨fun M0 z0 _ => Classical.epsilon fun k => ∀ k', k ≤ k' → ∀ x, z0.Cl x →
    hasNonzeroMinorModAtEveryPrime z0 (M0.R.factorial ^ 4) k' x, fun Φ hB a y hy c hc => ?_⟩
  have hk := Classical.epsilon_spec (exists_forall_hasNonzeroMinorMod_atEveryPrime (Φ.z 0) hI (Φ.full 0) Φ.lev0 ((Φ.M 0).R.factorial ^ 4)
    (pow_ne_zero _ (Nat.factorial_ne_zero _))) (Φ.k 0) (hB 0)
  by_contra h1
  obtain ⟨c0, hN0, hc0⟩ := chainCount_norm hI.gi ⟨X.hyp.1.2.2.1, Or.inr ⟨_, _, _, _, _, X.hyp.2.1⟩⟩ _ c hc h1
  have hop : ∀ l, IsOpen (Φ.V l : Set X.F) := fun l => (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.1
  obtain ⟨β, hβ⟩ := chainCount_line (Φ.V 0) (hop 0) (Φ.M 0).ab (isHom_level_ab₂_atEveryPrime Φ 0) c0
  obtain ⟨m, hm, hnear⟩ := exists_pointStabilizer_subset_of_isOpen_atEveryPrime Φ hNL a y hy (⋃ n ∈ chainStabilizer₂AtEveryPrime Φ hNL y, {v | n⁻¹ * v ∈ Φ.V (0 + 1)})
    (isOpen_biUnion fun n _ => (hop (0 + 1)).preimage (continuous_const.mul continuous_id))
    fun v hv => Set.mem_biUnion hv (by simp)
  have hst : ∀ n ∈ pointStabilizer₂AtEveryPrime Φ hNL m (y m) 0, ∃ t : ℤ_[p], ∀ i, (p : ℤ_[p]) ^ Φ.k 0 ∣ (Φ.M 0).ab n i - t * β i := by
    intro n hn
    obtain ⟨n0, hn0, hv⟩ := Set.mem_iUnion₂.mp (hnear n hn)
    have hn00 := ((mem_chainStabilizer₂_atEveryPrime Φ hNL y n0).mp hn0).1
    obtain ⟨t, ht⟩ := hβ n0 hn00 (hN0 hn0)
    obtain ⟨hv0, hv1⟩ := ((Φ.s 0).hV _).mp hv
    refine ⟨t, fun i => ?_⟩
    have e := (isHom_level_ab₂_atEveryPrime Φ 0 i).2 n0 hn00 _ hv0
    simp only [mul_inv_cancel_left, ht, Pi.smul_apply, smul_eq_mul] at e
    rw [e, add_sub_cancel_left]
    exact hv1 i
  obtain ⟨x, -, hx⟩ := (hy m).1.2
  have hcl : (Φ.z 0).Cl (Φ.x0 (ancestorAtLevel₄AtEveryPrime Φ x 0 (Nat.zero_le m))) :=
    (hB0 X A Φ).2.2.2.2.1.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have one : ∀ (σ : (Φ.z 0).G.De) (b : (Φ.M 0).B), σ.1 (Φ.x0 (ancestorAtLevel₄AtEveryPrime Φ x 0 (Nat.zero_le m))) =
      Φ.x0 (ancestorAtLevel₄AtEveryPrime Φ x 0 (Nat.zero_le m)) + (Φ.z 0).β b → ∃ (e : ℕ) (t : ℤ_[p]), e ∣ (Φ.M 0).R.factorial ^ 2 ∧
      ∀ i, (p : ℤ_[p]) ^ Φ.k 0 ∣ e * b i - t * β i := by
    intro σ b hb
    obtain ⟨d, hd0, hd, w, hw, hσ⟩ := exists_pow_coordinateAction_eq_nF_atEveryPrime Φ hI hNL hPR hB0 hYY hG σ a y hy
    have hwc : w ∈ Cyc c0 := hc0 w (conj_mem_chainStabilizer₂_atEveryPrime Φ hNL _ y w hw hσ)
    obtain ⟨t0, ht0⟩ := hβ w⁻¹ (inv_mem hw) (inv_mem hwc)
    obtain ⟨u, hu, hs⟩ := exists_iterates_cluster_shift₆_atEveryPrime Φ hI hNL hPR hm (y m) x hx (σ ^ d) w hw (hσ m) (d • b)
      (pow_apply_eq_add_beta_nsmul₃_atEveryPrime (Φ.z 0) _ σ b hb d)
    obtain ⟨d', hd0', hd', n, hn, n', hn', hcg⟩ := exists_nsmul_shift_congr_ab_sub_atEveryPrime Φ hI hNL hPR hB0 hm a (y m) (hy m).1.1 u hu _ _ hs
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

end AbsoluteGrothendieck.W77.ChainCounting
