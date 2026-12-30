import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.Construction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.NoFixedPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.FrattiniMultiplier
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.ClosureOfPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.ConjugatingElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.Nilpotency
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.UniformPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.CommutationRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.UnipotentLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PowerOfP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Characters.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.UnitLogarithm

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.C (IsOpenInvariant IsFrattiniTrivial)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection PreservesSubgroupFamily PowerHasSingleRoot Kb)
open ProPGrothendieck.SO.F (lm)
open MulAut (conj)
open Multiplicative
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem unipotent_conj₂ {W : Subgroup Y.Q} {u S : MulAut Y.Q} (cS : Continuous S) (eS : IsOpenInvariant S W) (h : SO.U.isUnipotentOnForms W u) : SO.U.isUnipotentOnForms W (S * u * S⁻¹) := by
  obtain ⟨m, hm⟩ := h
  have XZ : pb S⁻¹ * pb S = 1 := by rw [← SO.U.pullback_mul₂, mul_inv_cancel]; rfl
  have ZX : pb S * pb S⁻¹ = 1 := by rw [← SO.U.pullback_mul₂, inv_mul_cancel]; rfl
  have b : pb (S * u * S⁻¹) - 1 = pb S⁻¹ * (pb u - 1) * pb S := by
    rw [SO.U.pullback_mul₂, SO.U.pullback_mul₂, mul_sub, sub_mul, mul_one, XZ, mul_assoc]
  have key : ∀ r : ℕ, (pb (S * u * S⁻¹) - 1) ^ r = pb S⁻¹ * (pb u - 1) ^ r * pb S := fun r => by
    induction r with
    | zero => simp [XZ]
    | succ r ih =>
      rw [pow_succ, ih, b, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc (pb S) (pb S⁻¹), ZX, one_mul]
  refine ⟨m, fun l hl => ?_⟩
  rw [key, Module.End.mul_apply, Module.End.mul_apply, hm (pb S l) (C.isForm_comp_of_isOpenInvariant hl cS eS)]
  simp
def mdσ (S : MulAut Y.Q) {O : Subgroup Y.Q} (e : IsOpenInvariant S O) : MulAut O where
  toFun y := ⟨S y, (e.2 _).2 y.2⟩
  invFun y := ⟨S⁻¹ y, (e.inv.2 _).2 y.2⟩
  left_inv y := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
theorem mdσ_pow (S : MulAut Y.Q) {O : Subgroup Y.Q} (e : IsOpenInvariant S O) (r : ℕ) : ∀ y : O, ((mdσ S e ^ r) y).1 = (S ^ r) y.1 := by
  induction r with
  | zero => intro y; rfl
  | succ r ih => intro y; rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, ih]; rfl
theorem mem_iInf_Vo_iff {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} (x : O) : x ∈ ⨅ i, RelativeTowerStep X O i ↔ x.1 ∈ FrattiniTowerIntersection X O := by
  simp [Subgroup.mem_iInf, Subgroup.mem_subgroupOf]
theorem padicLog_unit_pow {q : ℤ_[p]ˣ} (hq : ‖(q : ℤ_[p]) - 1‖ < 1) (m : ℕ) : lm p (zC p ((q ^ m : ℤ_[p]ˣ) : ℤ_[p])) = m * lm p (zC p q) := by
  obtain ⟨c, a, e, -⟩ := fr_q hq
  have hq' : ‖((q ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd] at hq ⊢
    rw [Units.val_pow_eq_pow_val]
    exact hq.trans (by simpa using sub_dvd_pow_sub_pow (q : ℤ_[p]) 1 m)
  obtain ⟨c', a', e', -⟩ := fr_q hq'
  have a2 : MarkedExtensions₂.B.laL p ((((q ^ m : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) (m • c) := by simpa using MarkedExtensions₂.B.isLog_pow a m
  have := tendsto_nhds_unique (f := fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • ((((q ^ m : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ^ p ^ k - 1)) a' a2
  rw [e', e, this]
  simp
theorem exists_noFixedPointOfPowerLift {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {s : MulAut Y.Q} {q u : ℤ_[p]ˣ} (tp : IsInfiniteTwistedPairMultiplier τ s q u) (ss : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (st : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (hq : ‖(q : ℤ_[p]) - 1‖ < 1)
    {X : Subgroup Y.Q → Subgroup Y.Q} (t1 : SO.U.IsSubgroupTower X) (t2 : PreservesSubgroupFamily X (τ (ofAdd 1))) (t3 : PreservesSubgroupFamily X s) (t4 : PowerHasSingleRoot X (τ (ofAdd 1))) (ht : HasMultiplier₂ (τ (ofAdd 1)) 1) (vu : IsVirtuallyUnipotentOnLayers (.zpowers (τ (ofAdd 1))))
    {k : ℕ} (k0 : k ≠ 0) (hM : lm p (zC p u) = (k + 2) * lm p (zC p q)) (nk : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (lg (τ (ofAdd 1)))^[k + 1] l = 0)
    {O : Subgroup Y.Q} (oO : IsOpen (O : Set Y.Q)) (np : ∀ N ≠ 0, IsOpenInvariant (s ^ (N : ℕ)) O → ∀ x ∈ O, ∀ y ∈ O, (y * x * y⁻¹)⁻¹ * (s ^ N) x ∈ FrattiniTowerIntersection X O → x ∈ FrattiniTowerIntersection X O) :
    ∃ σ, NoFixedPointOfPowerLift (p := p) (RelativeTowerStep X O) σ ∧ ∃ (Γ : FloorPairingModule p O (RelativeTowerStep X O) σ k) (u' π : _), IsTowerTopHomology (τ (ofAdd 1)) s (lm p (zC p q)) Γ u' π := by
  obtain ⟨T0a, -, -⟩ := SO.U.t0_of p Y X O t1 oO
  obtain ⟨n, n0, g, gO, h1⟩ := SO.U.t1_of (SO.U.rootsOfFiniteOrder_of VirtuallySolubleAction.sectionsFoxVectorsFibres_holds (VirtuallySolubleAction.boundedFunctionRingProperties_of_noetherianFactorial VirtuallySolubleAction.boundedRingNoetherianFactorial_holds VirtuallySolubleAction.mk_holds)) SO.U.auxiliary_proposition_of SO.U.t0_of p Y X O (τ (ofAdd 1)) t1 oO ht.1 vu t2 t4
  obtain ⟨u', hu'⟩ : ∃ u', u' = τ (ofAdd 1) ^ n * conj g := ⟨_, rfl⟩
  obtain ⟨kb, lgs⟩ := h1 u' hu'
  obtain ⟨G, G1, G2, -, -⟩ := gr_ad Y
  have pt := G2 _ (G1 _ st)
  have ps := G2 _ (G1 _ ss)
  have pu : IsFrattiniTrivial p u' := by rw [hu', SO.U.mul_conj_eq_conj_mul]; exact C.Pp_conj_mul _ (pt.pow n)
  obtain ⟨υ, cυ, υ1⟩ := exists_continuous_oneParameterGroup pu
  obtain ⟨a, ha⟩ := towerModule_up_key ps oO (one_mem O)
  obtain ⟨m, m0, hm⟩ : ∃ m ≠ 0, ∀ y, y⁻¹ * (s ^ m) y ∈ O := ⟨p ^ a, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun y => (ha a le_rfl y).1⟩
  have eSO : IsOpenInvariant (s ^ m) O := ⟨oO, fun y => ⟨fun h => by simpa using mul_mem h (inv_mem (hm y)), fun h => by simpa using mul_mem h (hm y)⟩⟩
  have cS : Continuous ⇑(s ^ m) := C.continuous_coe_pow ps.1 m
  have oV := fun i => (T0a i).1
  have fl : ∀ κ : MulAut Y.Q, Continuous κ → PreservesSubgroupFamily X κ → IsOpenInvariant κ O → ∀ i, IsOpenInvariant κ (FrattiniTowerStep X O i) := fun κ c ks e i => SO.U.preserves_of_map_eq (oV i) ((T0a i).2.2.2 κ c ks (SO.U.t1_mk e))
  have eS := fl _ cS (SO.U.preservesSubgroupFamily_pow ps.1 t3 m) eSO
  have eu := fl u' pu.1 (hu' ▸ SO.U.preservesSubgroupFamily_mul (SO.U.t1_cc g) (SO.U.preservesSubgroupFamily_pow pt.1 t2 n) (t1.2 _ ⟨g, rfl⟩)) (SO.U.preserves_of_trivialOnQuotient oO kb)
  have nV : ∀ i, ∀ y ∈ O, IsOpenInvariant (conj y) (FrattiniTowerStep X O i) := fun i y hy => fl _ (SO.U.t1_cc y) (t1.2 _ ⟨y, rfl⟩) (SO.U.preserves_conj_of_mem oO hy) i
  have mo : ∀ i j, i ≤ j → FrattiniTowerStep X O j ≤ FrattiniTowerStep X O i := fun i j h => antitone_nat_of_succ_le (fun i => (T0a i).2.2.1) h
  have cH : IsClosed (FrattiniTowerIntersection X O : Set Y.Q) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i => (FrattiniTowerStep X O i).isClosed_of_isOpen (oV i)
  have hu1 : HasMultiplier₂ u' 1 := by rw [hu']; simpa using C.multiplier_Hm_mul (C.hasMultiplier_pow ht n) (C.hasMultiplier_conj_one g)
  have Z := unipotent_and_difference_mem_of_padic_power cυ
  obtain ⟨η, rel⟩ := exists_pow_mul_oneParameter_eq_conj_mul tp cυ (υ1.trans hu') m
  rw [υ1] at Z rel
  have eυ : ∀ z i, IsOpenInvariant (υ z) (FrattiniTowerStep X O i) := fun z i => ((Z z).2.2 _ (eu i)).1
  have kυ : ∀ z, ∀ w ∈ O, υ z w * w⁻¹ ∈ FrattiniTowerIntersection X O := fun z => ((Z z).2.2 O (SO.U.preserves_of_trivialOnQuotient oO kb)).2.2 _ cH fun y hy => (kb.2 y).2 hy
  have ηH : η ∈ FrattiniTowerIntersection X O := Subgroup.mem_iInf.2 fun i => mem_of_unipotent_eq_conj_mul (A := s ^ m * u' * (s ^ m)⁻¹) ((Z _).1 pu) ((cS.comp pu.1).comp (C.continuous_inv_mulAut_of_t2 cS)) (((eS i).mul (eu i)).mul (eS i).inv) (eυ _ i)
    (unipotent_conj₂ cS (eS i) (SO.U.isUnipotentOnForms_iff_exists_log.2 (lgs i))) (((Z _).2.2 _ (eu i)).2.1 (SO.U.isUnipotentOnForms_iff_exists_log.2 (lgs i))) (by rw [rel, mul_inv_cancel_right])
  obtain ⟨I, pa⟩ := C.intersection_numbers_exist p Y
  have D : mdD X O I u' (s ^ m) υ η (q ^ m) (u ^ m) k :=
    { pa := pa, oV := oV, nV := nV, mo := mo, hu := hu1, eu := eu, nu := fun i => twisted_pow_sub_one_pow_eq_zero_of_log st hu' (eu i) (Classical.choose_spec (lgs i)) (nk _ (oV i)), hS := C.hasMultiplier_pow tp.2.1 m, eS := eS,
      cυ := cυ, υ1 := υ1, kυ := kυ, eυ := eυ, rel := rel, ηH := ηH }
  have fo : IsOfFinOrder (u ^ m / (q ^ m) ^ (k + 2)) := by
    have := (isOfFinOrder_multiplier_div_pow tp.2.1 ss hq hM).pow (n := m)
    rwa [div_pow, ← pow_mul, mul_comm (k + 2) m, pow_mul] at this
  obtain ⟨Γ, π, e1, e2, e3, e4, e5, e6⟩ := D.mod k0 fo (mdσ (s ^ m) eSO) fun _ => rfl
  refine ⟨mdσ (s ^ m) eSO, ⟨fun i => ⟨fun x => (eS i).2 x.1, ?_⟩, fun N x y N0 h => ?_⟩, Γ, u', π, ⟨n, n0, g, gO, hu'⟩, kb, lgs, ⟨m, m0, fun _ => rfl, ?_, η, ηH, e2, υ, cυ, υ1, ?_⟩, e3, e4, e5, I, pa, e6⟩
  · obtain ⟨b, hb⟩ := towerModule_up_key (ps.pow m) (oV i) (one_mem _)
    refine ⟨b, fun x => ?_⟩
    show (x : Y.Q)⁻¹ * ((mdσ (s ^ m) eSO ^ p ^ b) x).1 ∈ FrattiniTowerStep X O i
    rw [mdσ_pow]
    exact (hb b le_rfl x).1
  · refine (mem_iInf_Vo_iff x).2 (np (m * N) (mul_ne_zero m0 N0) (by rw [pow_mul]; exact eSO.pow N) x x.2 y y.2 ?_)
    have := (mem_iInf_Vo_iff _).1 h
    rw [pow_mul, ← mdσ_pow (s ^ m) eSO N x]
    exact this
  · rw [e1]; exact padicLog_unit_pow hq m
  · rw [e1]; exact rel
theorem existsTowerHomologyModule_of_rootTowerProperties (fr : AffineActionFrame) (tx : RootTowerProperties) : ExistsTowerHomologyModule := by
  intro p _ Y τ s q u tp ss st hq k bk O dp _
  obtain ⟨t1, t2, t3, t4, -⟩ := tx p Y τ s q u tp ss st hq k bk
  obtain ⟨-, ht, vu, -⟩ := fr p Y τ s q u tp ss st hq
  exact exists_noFixedPointOfPowerLift tp ss st hq t1 t2 t3 t4 ht vu bk.1 bk.2.1 (fun U o l h => (bk.2.2.2 U o l h).1) dp.1 (mem_Hs_of_lift_pow_fixes fr tx p Y τ s q u tp ss st hq k bk O dp.1)
end ProPGrothendieck.SO.A.B
