import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.ChainStabilisers.OpenNeighbourhoods
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

theorem approximant_level_zero_beta_eq (t : ℕ) (b : (Φ.M 0).B) : (Φ.zt t 0).β b = (Φ.z 0).β b := by
  show ∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (form ((p : ℂ_[p]) ^ Φ.e t 0 j • (Φ.z 0).c j) b) =
    ∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (form ((Φ.z 0).c j) b)
  simp only [Φ.e0, pow_zero, one_smul]

theorem exists_iterates_cluster_shift (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) {m : ℕ} (hm : 0 < m) (y : Φ.J m → Φ.C 0)
    (x : Φ.I m) (hx : Φ.PointTendsTo₂ m x y) (δ : (Φ.z 0).G.De) (w : X.F) (hw : w ∈ Φ.V 0)
    (h : coordinatewiseAction Φ δ y = Φ.nF m w y) (b : (Φ.M 0).B)
    (hb : δ.1 (Φ.x0 (ancestorAtLevel Φ x 0 hm.le)) = Φ.x0 (ancestorAtLevel Φ x 0 hm.le) + (Φ.z 0).β b) :
    ∃ u : ℕ → Φ.I m, (∀ i, Φ.PointTendsTo₂ m (u i) y) ∧ ∀ i, Φ.CongrModLevel 0 (Φ.clu 0 (ancestorAtLevel Φ (u i) (0 + 1) hm))
      (Φ.clu 0 (ancestorAtLevel Φ x (0 + 1) hm) + i • (b + (Φ.M 0).ab w⁻¹)) := by
  obtain ⟨T, h1, h2⟩ := hPR X A Φ 0 w⁻¹ (inv_mem hw) fun _ => δ
  have hb' : ∀ t, δ.1 (Φ.rep 0 (ancestorAtLevel Φ x 0 hm.le) t) =
      Φ.rep 0 (ancestorAtLevel Φ x 0 hm.le) t + (show Φ.C 0 from (Φ.zt t 0).β b) := fun t => by
    rw [Φ.rep0, approximant_level_zero_beta_eq]; exact hb
  obtain ⟨h3, h4⟩ := h2 (ancestorAtLevel Φ x 0 hm.le) b (Filter.Eventually.of_forall fun t => ⟨⟨b, hb' t⟩, fun i => by
    have e := congrFun (P_eq_of_apply_eq_add_beta (Φ.zt t 0) hI (Φ.rep 0 (ancestorAtLevel Φ x 0 hm.le) t) δ b (hb' t)) i
    exact Eq.mpr (congrArg (fun z => (p : ℤ_[p]) ^ Φ.k 0 ∣ z - b i) e) (by simp)⟩)
  have hTa : ∀ (x' : Φ.I m) j (hj : j ≤ m), ancestorAtLevel Φ (T m x') j hj = T j (ancestorAtLevel Φ x' j hj) := fun x' j hj =>
    ancestorAtLevel_map Φ (i := 0) T (fun l hl => (h1 l hl).2.1) x' (m - j) j (by omega) (Nat.zero_le _) hj
  have key : ∀ i : ℕ, Φ.PointTendsTo₂ m ((T m)^[i] x) y ∧ ancestorAtLevel Φ ((T m)^[i] x) 0 hm.le = ancestorAtLevel Φ x 0 hm.le ∧
      Φ.CongrModLevel 0 (Φ.clu 0 (ancestorAtLevel Φ ((T m)^[i] x) (0 + 1) hm))
        (Φ.clu 0 (ancestorAtLevel Φ x (0 + 1) hm) + i • (b + (Φ.M 0).ab w⁻¹)) := by
    intro i
    induction i with
    | zero => exact ⟨hx, rfl, fun k => by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, by rw [hTa, ih.2.1, h3], fun k => ?_⟩
      · have e := (h1 m (Nat.zero_le _)).2.2 _ y (coordinatewiseAction Φ δ y) ih.1 (Filter.Eventually.of_forall fun t j => rfl)
        exact Eq.mp (congrArg (fun z => Φ.PointTendsTo₂ m (T m ((T m)^[i] x)) z) (levelAction_inv_of_eq Φ hNL m w hw y _ h.symm)) e
      · have e := h4 (ancestorAtLevel Φ ((T m)^[i] x) (0 + 1) hm) (by rw [← ancestorAtLevel_eq_parent Φ _ 0 hm]; exact ih.2.1) k
        rw [hTa]
        have := dvd_add e (ih.2.2 k)
        convert this using 1
        simp only [Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
        push_cast
        ring
  exact ⟨fun i => (T m)^[i] x, fun i => (key i).1, fun i => (key i).2.2⟩

theorem procyclicLimitSubgroupTrivial_of_limitPointProperties (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) (hYY : LimitPointProperties p) :
    procyclicLimitSubgroupTrivial p hNL := by
  intro X A hG
  refine ⟨fun M0 z0 _ => Classical.epsilon fun k => ∀ k', k ≤ k' → ∀ x, z0.Cl x →
    hasPeriodPairWithNonzeroMinor z0 (M0.R.factorial ^ 4) k' x, fun Φ hB a y hy c hc => ?_⟩
  have hk := Classical.epsilon_spec (eventually_two_forall_zeroExponentPoints (Φ.z 0) hI (Φ.full 0) Φ.lev0 ((Φ.M 0).R.factorial ^ 4)
    (pow_ne_zero _ (Nat.factorial_ne_zero _))) (Φ.k 0) (hB 0)
  by_contra h1
  obtain ⟨c0, hN0, hc0⟩ := chainCount_norm hI.gi ⟨X.hyp.1.2.2.1, Or.inl X.hyp.1.2.2.2.1⟩ _ c hc h1
  have hop : ∀ l, IsOpen (Φ.V l : Set X.F) := fun l => (hNL X A Φ.toSc l).2.2.2.2.2.2.2.1
  obtain ⟨β, hβ⟩ := chainCount_line (Φ.V 0) (hop 0) (Φ.M 0).ab (isHom_ab_coord₅ Φ 0) c0
  obtain ⟨m, hm, hnear⟩ := exists_stabiliser_subset_of_chainStabiliser_subset Φ hNL a y hy (⋃ n ∈ chainStabiliser Φ hNL y, {v | n⁻¹ * v ∈ Φ.V (0 + 1)})
    (isOpen_biUnion fun n _ => (hop (0 + 1)).preimage (continuous_const.mul continuous_id))
    fun v hv => Set.mem_biUnion hv (by simp)
  have hst : ∀ n ∈ levelStabiliser Φ hNL m (y m) 0, ∃ t : ℤ_[p], ∀ i, (p : ℤ_[p]) ^ Φ.k 0 ∣ (Φ.M 0).ab n i - t * β i := by
    intro n hn
    obtain ⟨n0, hn0, hv⟩ := Set.mem_iUnion₂.mp (hnear n hn)
    have hn00 := ((mem_chainStabiliser_iff Φ hNL y n0).mp hn0).1
    obtain ⟨t, ht⟩ := hβ n0 hn00 (hN0 hn0)
    obtain ⟨hv0, hv1⟩ := ((Φ.s 0).hV _).mp hv
    refine ⟨t, fun i => ?_⟩
    have e := (isHom_ab_coord₅ Φ 0 i).2 n0 hn00 _ hv0
    simp only [mul_inv_cancel_left, ht, Pi.smul_apply, smul_eq_mul] at e
    rw [e, add_sub_cancel_left]
    exact hv1 i
  obtain ⟨x, -, hx⟩ := (hy m).1.2
  have hcl : (Φ.z 0).Cl (Φ.x0 (ancestorAtLevel Φ x 0 (Nat.zero_le m))) :=
    (hB0 X A Φ).2.2.2.2.1.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have one : ∀ (σ : (Φ.z 0).G.De) (b : (Φ.M 0).B), σ.1 (Φ.x0 (ancestorAtLevel Φ x 0 (Nat.zero_le m))) =
      Φ.x0 (ancestorAtLevel Φ x 0 (Nat.zero_le m)) + (Φ.z 0).β b → ∃ (e : ℕ) (t : ℤ_[p]), e ∣ (Φ.M 0).R.factorial ^ 2 ∧
      ∀ i, (p : ℤ_[p]) ^ Φ.k 0 ∣ e * b i - t * β i := by
    intro σ b hb
    obtain ⟨d, hd0, hd, w, hw, hσ⟩ := exists_coordinatewiseAction_pow_eq_nF Φ hI hNL hPR hB0 hYY hG σ a y hy
    have hwc : w ∈ Cyc c0 := hc0 w (conj_mem_chainStabiliser Φ hNL _ y w hw hσ)
    obtain ⟨t0, ht0⟩ := hβ w⁻¹ (inv_mem hw) (inv_mem hwc)
    obtain ⟨u, hu, hs⟩ := exists_iterates_cluster_shift Φ hI hNL hPR hm (y m) x hx (σ ^ d) w hw (hσ m) (d • b)
      (pow_apply_eq_add_beta_nsmul (Φ.z 0) _ σ b hb d)
    obtain ⟨d', hd0', hd', n, hn, n', hn', hcg⟩ := exists_smul_cluster_shift_from_stabiliser Φ hI hNL hPR hB0 hm a (y m) (hy m).1.1 u hu _ _ hs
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
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
end

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem freeness_of_limitSubgroupInProcyclic₂ (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) (hYY : LimitPointProperties p)
    (hE : limitSubgroupInProcyclic p hNL) : FreenessStatement p :=
  freeness_of_inProcyclic_of_procyclicTrivial hNL hE (procyclicLimitSubgroupTrivial_of_limitPointProperties hI hNL hPR hB0 hYY)

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
end
