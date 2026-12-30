import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.Powers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PowerOfP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.BoundedFunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
structure rlC (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (t u : MulAut Y.Q) : Prop where
  tw : SO.U.IsSubgroupTower X
  oO : IsOpen (O : Set Y.Q)
  sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t
  hm : HasMultiplier₂ t 1
  vu : IsVirtuallyUnipotentOnLayers (zpowers t)
  ni : ∀ n : ℕ, n ≠ 0 → t ^ n ∉ In Y
  hu : ∃ n ≠ 0, ∃ g ∈ O, u = t ^ (n : ℕ) * conj g
  kb : Kb O u (FrattiniTowerIntersection X O)
  un : ∀ i, ∃ N, IsUnipotentLogarithm (FrattiniTowerStep X O i) u N
  bn : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ y, y ∈ SaturatedLogarithmImage (zpowers t) U ↔ y ∈ U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t l = 0 → l y = 0
theorem hasMultiplier_one_inv {k : MulAut Y.Q} (h : HasMultiplier₂ k 1) : HasMultiplier₂ k⁻¹ 1 := ⟨continuous_inv_mulAut_of_t2 h.1, fun l m c d => by
  have := h.2 (l.comp k⁻¹.toMonoidHom) (m.comp k⁻¹.toMonoidHom) (c.comp (continuous_inv_mulAut_of_t2 h.1)) (d.comp (continuous_inv_mulAut_of_t2 h.1))
  simpa [om] using this.symm⟩
theorem zpowers_Sm_and_Hm {t : MulAut Y.Q} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (hm : HasMultiplier₂ t 1) : ∀ k ∈ zpowers t, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k ∧ HasMultiplier₂ k 1 := by
  rintro _ ⟨z, rfl⟩
  refine ⟨P.automorphism_condition_top_iff.2 (P.cg_cl.1 (Subgroup.zpow_mem (Subgroup.closure {k : MulAut Y.Q | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}) (Subgroup.subset_closure sm) z)), ?_⟩
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using hasMultiplier_pow hm n
  · simpa using hasMultiplier_one_inv (show HasMultiplier₂ (t ^ n) 1 by simpa using hasMultiplier_pow hm n)
variable {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {t u : MulAut Y.Q} (h : rlC X O t u)
include h
theorem rlC.op (i : ℕ) : IsOpen (FrattiniTowerStep X O i : Set Y.Q) := SO.U.t0_op h.oO i
omit h in
theorem floor_antitone : Antitone (FrattiniTowerStep X O) := antitone_nat_of_succ_le frattiniTowerStep_succ_le
omit h in
theorem Hs_le_Vn (i : ℕ) : FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := iInf_le _ i
theorem rlC.ke (i : ℕ) : IsOpenInvariant u (FrattiniTowerStep X O i) := ⟨h.op i, fun y =>
  ⟨fun m => inv_mem_iff.1 ((mul_mem_cancel_left m).1 (Hs_le_Vn i ((h.kb.2 y).2 ((h.kb.2 y).1.1 (t0_le i m))))),
    fun m => (mul_mem_cancel_right (inv_mem m)).1 (Hs_le_Vn i ((h.kb.2 y).2 (t0_le i m)))⟩⟩
theorem rlC.kB (i : ℕ) : Kb (FrattiniTowerStep X O i) u (saturatedLogImage X O t i) := by
  obtain ⟨j, e, g⟩ := (eventually_prime_pow_stabilizes_and_unipotent (zpowers_Sm_and_Hm h.sm h.hm) (h.op i) h.vu (Subgroup.mem_zpowers t)).exists
  obtain ⟨n, -, w, -, hu⟩ := h.hu
  obtain ⟨M, M0, a, c, m, hM⟩ := t1_P (h.op i) h.sm.1 n w (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
  exact trivialOnQuotient_of_unipotent_of_pow M0 rk_st h.kb.1 (h.ke i) (isUnipotentOnForms_iff_exists_log.2 (h.un i)) (trivialOnQuotient_pow (trivialMod_saturatedLogarithmImage (pow_mem (Subgroup.mem_zpowers t) _) (continuous_coe_pow h.sm.1 _) e g) a) m (hu ▸ hM)
theorem rlC.vp : PrimePowerUnipotentOnLayers u := by
  obtain ⟨n, -, w, -, hu⟩ := h.hu
  refine virtuallyUnipotent_of_forall_characteristic (P.automorphism_condition_top_iff.2 (by rw [hu, mul_conj_eq_conj_mul]; exact Pp_conj_mul _ ((P.automorphism_condition_top_iff.1 h.sm).pow n))) fun W cW => ?_
  obtain ⟨n', n0, g⟩ := h.vu t (Subgroup.mem_zpowers t) W cW
  obtain ⟨M, M0, a, c, m, hM⟩ := t1_P cW.1 h.sm.1 n w n0
  exact ⟨M, M0, isUnipotentOnForms_iff_exists_log.1 (by
    rw [hu, hM]
    exact isUnipotentOnForms_mul_conj (continuous_coe_pow (continuous_coe_pow h.sm.1 _) _) (Ke_of_Cr cW (continuous_coe_pow (continuous_coe_pow h.sm.1 _) _)) m (isUnipotentOnForms_pow (isUnipotentOnForms_iff_exists_log.2 g) a))⟩
theorem rlC.rt (i : ℕ) : ∃ (r : ℕ) (c : Fin r → FrattiniTowerStep X O i), SO.U.HasRootsOnCharacters (FrattiniTowerStep X O i) u (saturatedLogImage X O t i) c :=
  rootsOfFiniteOrder_of VirtuallySolubleAction.sectionsFoxVectorsFibres_holds (VirtuallySolubleAction.boundedFunctionRingProperties_of_noetherianFactorial VirtuallySolubleAction.boundedRingNoetherianFactorial_holds VirtuallySolubleAction.mk_holds) p Y _ _ u _ (h.op i) rk_st (h.kB i) (h.un i).choose_spec h.vp
theorem rlC.mo {i j : ℕ} (le : i ≤ j) : saturatedLogImage X O t j ≤ saturatedLogImage X O t i := saturatedLogarithmImage_mono (zpowers_Sm_and_Hm h.sm h.hm) (h.op j) (floor_antitone le)
theorem rlC.ro (ro : RootsMapOntoRoots) {i j : ℕ} (le : i ≤ j) {r r'} {c : Fin r → FrattiniTowerStep X O i} {c' : Fin r' → FrattiniTowerStep X O j} (R : SO.U.HasRootsOnCharacters (FrattiniTowerStep X O i) u (saturatedLogImage X O t i) c) (R' : SO.U.HasRootsOnCharacters (FrattiniTowerStep X O j) u (saturatedLogImage X O t j) c')
    (ne : saturatedLogImage X O t i ≠ FrattiniTowerStep X O i) : (∀ b, ∃ b', (c b : Y.Q)⁻¹ * c' b' ∈ saturatedLogImage X O t i) ∧ ∀ b', ∃ b, (c b : Y.Q)⁻¹ * c' b' ∈ saturatedLogImage X O t i :=
  ro p Y u _ _ _ _ (floor_antitone le) (h.mo le) (h.op j) rk_st rk_st h.vp _ r r' c c' (h.un j).choose_spec (h.kB i) (h.kB j) R R' ne
theorem rlC.ch (i : ℕ) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom (FrattiniTowerStep X O i) l) : lg t l = 0 ↔ pb u l = l := by
  obtain ⟨N, hN⟩ := h.un i
  obtain ⟨n, n0, g, -, eu⟩ := h.hu
  obtain ⟨M, M0, e, y, yU, hM⟩ := t1_P (h.op i) h.sm.1 n g one_ne_zero
  rw [pow_one, ← eu] at hM
  have e0 : (e : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 fun z => h.ni (n * M) (mul_ne_zero n0 M0) (by
    obtain ⟨w', o⟩ := t1_c1 (t ^ n) ((t ^ n) g) M
    rw [← mul_conj_eq_conj_mul, ← eu, hM, z, pow_zero, one_mul, ← pow_mul] at o
    exact ⟨w'⁻¹ * y, by rw [map_mul, o, map_inv, inv_mul_cancel_left]⟩)
  have f : lg t l = (((e : ℂ_[p])⁻¹ * M) • N) l := by
    rw [LinearMap.smul_apply, mul_smul, Nat.cast_smul_eq_nsmul, ← SO.P.log_pow_form_eq_smul hN M hl, eq_inv_smul_iff₀ e0, eq_comm]
    obtain ⟨C, le, cr⟩ := exists_cr_le_of_isOpen (h.op i)
    refine funext fun x => Filter.Tendsto.limUnder_eq ((((tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero h.sm cr 2).choose_spec l (VirtuallySolubleAction.logarithmCondition_mono (VirtuallySolubleAction.matrixLog_ho hl) le le_rfl)).2.1 e x).congr fun j => ?_)
    obtain ⟨z, o, w⟩ := exists_mem_mul_conj_pow_eq ((h.ke i).pow M) (inv_mem yU) (p ^ j)
    rw [eq_mul_inv_of_mul_eq hM.symm, ← map_inv, w]
    exact congrArg (fun a => _ * (a - _)) (congrFun (form_comp_conj (isForm_comp_of_isOpenInvariant hl (continuous_coe_pow (continuous_coe_pow h.kb.1 M) _) (((h.ke i).pow M).pow _)) o) x)
  rw [f, LinearMap.smul_apply, smul_eq_zero_iff_right (mul_ne_zero (inv_ne_zero e0) (Nat.cast_ne_zero.2 M0))]
  refine ⟨fun z => funext (form_apply_eq_of_log_eq_zero ⟨N, hN⟩ hl (by simpa [z] using SO.P.log_pow_form_eq_smul hN 1 hl)), fun z => ?_⟩
  obtain ⟨_, -, rfl⟩ := hN
  simp [pow_succ, z]
theorem rlC.mB (i : ℕ) {y : Y.Q} : y ∈ saturatedLogImage X O t i ↔ y ∈ FrattiniTowerStep X O i ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom (FrattiniTowerStep X O i) l → pb u l = l → l y = 0 :=
  (h.bn _ (h.op i) y).trans (and_congr_right' (forall₂_congr fun _ hl => by rw [h.ch i hl]))
theorem rlC.cj (i : ℕ) {y : Y.Q} (yO : y ∈ O) : IsOpenInvariant (conj y) (FrattiniTowerStep X O i) :=
  preserves_of_map_eq (h.op i) (t0_mp h.oO (t1_cc y) (h.tw.2 _ ⟨y, rfl⟩) (t1_mk (preserves_conj_of_mem h.oO yO)) i)
theorem rlC.nB (i : ℕ) {y x : Y.Q} (yO : y ∈ O) (m : x ∈ saturatedLogImage X O t i) : y * x * y⁻¹ ∈ saturatedLogImage X O t i := by
  refine (h.mB i).2 ⟨((h.cj i yO).2 x).2 ((h.mB i).1 m).1, fun l hl e => ?_⟩
  refine ((h.mB i).1 m).2 (pb (conj y) l) (isForm_comp_of_isOpenInvariant hl (t1_cc y) (h.cj i yO)) (funext fun w => ?_)
  have a : y * (u y)⁻¹ ∈ FrattiniTowerStep X O i := Hs_le_Vn i (by simpa using inv_mem ((h.kb.2 y).2 yO))
  have b := congrFun (t1_ci a hl) (u (y * w * y⁻¹))
  have c := congrFun e (y * w * y⁻¹)
  simp only [pb, LinearMap.funLeft_apply, MulAut.conj_apply] at b c ⊢
  rw [← c, ← b]
  congr 1
  simp only [map_mul, map_inv]
  group
theorem rlC.cl (i : ℕ) : IsClosed (saturatedLogImage X O t i : Set Y.Q) := by
  have : (saturatedLogImage X O t i : Set Y.Q) = (FrattiniTowerStep X O i : Set Y.Q) ∩ ⋂ l : {l : Y.Q → ℂ_[p] // IsZeroExtendedHom (FrattiniTowerStep X O i) l ∧ pb u l = l}, {y | l.1 y = 0} := by
    ext y
    simp only [SetLike.mem_coe, h.mB i, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, and_imp]
  rw [this]
  exact ((FrattiniTowerStep X O i).isClosed_of_isOpen (h.op i)).inter (isClosed_iInter fun l => isClosed_eq l.2.1.1 continuous_const)
end ProPGrothendieck.SO.A.B
