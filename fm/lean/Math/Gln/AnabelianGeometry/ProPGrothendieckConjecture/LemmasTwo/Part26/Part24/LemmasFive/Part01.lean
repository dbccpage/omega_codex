import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.KummerCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.PullbackDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Finset Module ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open AbsoluteGrothendieck.L0 (Qb)
theorem finrank_map_add_finrank_inf_ker₄ {k E : Type} [Field k] [AddCommGroup E] [Module k E] (W : Submodule k E) [FiniteDimensional k W] (t : E →ₗ[k] E) : finrank k (W.map t) + finrank k ↥(W ⊓ LinearMap.ker t) = finrank k W := by
  rw [← (t.domRestrict W).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
theorem v0_g (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] {Y : Fn k} {d : Derivation k Y.F Y.F} {x : Y.F} (dx : d x = 1) {K : Dv k Y.F} (h : IsDivisorOfDualForm d K) {g : ℕ} (G : IsRiemannGenus k Y.F g) : finrank k (RiemannRochSubmodule₅ K) = g := by
  obtain ⟨t, ht⟩ := (hs_holds p k Y d x dx).1
  have a := rk_holds p k Y d x dx g t K G ht h 0
  rw [sub_zero, riemannRochDim_zero, deg_zero, riemannRochDim_eq_finrank] at a
  omega
theorem v0_dim (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] {Y T : Fn k} (ψ : Y.F →ₐ[k] T.F) {d : Derivation k Y.F Y.F} {d' : Derivation k T.F T.F} {x : Y.F} (dx : d x = 1)
    (c : ∀ a, d' (ψ a) = ψ (d a)) {K : Dv k Y.F} {K' : Dv k T.F} (h : IsDivisorOfDualForm d K) (h' : IsDivisorOfDualForm d' K') {l n : ℕ} (G : IsRiemannGenus k Y.F (n + 1 : ℕ)) (G' : IsRiemannGenus k T.F (l * n + 1 : ℕ)) (hl : l.Prime) (l0 : (l : k) ≠ 0)
    {γ : T.F ≃ₐ[k] T.F} (g1 : γ ^ l = 1) (g0 : γ ≠ 1) (f : ∀ a, γ (ψ a) = ψ a) (tr : ∀ z, ∃ a, ψ a = ∑ j ∈ range l, (γ ^ j) z) : dm k (TraceZeroRegularForms K' γ l) + n = l * n := by
  obtain ⟨m, rfl⟩ := (curvePullbackStatement_holds k Y T).1 ψ
  choose u hu using fun V : Place k Y.F => exists_isUnif_thm V
  obtain ⟨sur, d0, b, -⟩ := (curvePullbackStatement_holds k Y T).2 m u hu
  have dx' : d' (m.ψ x) = 1 := by rw [c, dx, map_one]
  have dg : l ≤ m.dg := by
    have : FiniteDimensional m.ψ.fieldRange T.F := finite_of_finrank_pos (Nat.pos_of_ne_zero d0)
    have := Fact.mk hl
    rw [← orderOf_eq_prime (x := deckMapEquiv m.ψ ⟨γ, f⟩) (p := l) (AlgEquiv.ext fun z => (congrFun (AlgEquiv.coe_pow _ l) z).trans ((congrFun (γ.coe_pow l) z).symm.trans (DFunLike.congr_fun g1 z)))
      fun e => g0 (AlgEquiv.ext fun z => DFunLike.congr_fun e z)]
    exact orderOf_le_card_univ.trans AlgEquiv.card_le
  have un := (riemannHurwitz_inequality_and_unramified_of_le curvePullbackStatement_holds m c h h').2 (by
    rw [u2_K hs_holds rk_holds p dx h G, u2_K hs_holds rk_holds p dx' h' G']
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (Int.ofNat_le.2 dg) (Int.natCast_nonneg n)])
  have o (τ a) : ord τ (m.ψ a) = ord (m.π τ) a := by rw [(b τ a).2, ord_unif _ (un τ _ (hu _)), mul_one]
  have e (τ) : K' τ = K (m.π τ) := by rw [(h' _ _ (un τ _ (hu _))).2, c, o, (h _ _ (hu _)).2]
  have pb (a) : m.ψ a ∈ RiemannRochSubmodule₅ K' ↔ a ∈ RiemannRochSubmodule₅ K := by simp only [mem_riemannRochSpace, map_eq_zero, e, o, sur.forall]
  have st (z) (a : z ∈ RiemannRochSubmodule₅ K') : γ z ∈ RiemannRochSubmodule₅ K' := (mem_riemannRochSpace _ _).2 (((mem_riemannRochSpace _ _).1 a).imp (fun y => by rw [y, map_zero]) fun y τ => by
    rw [e, ← proj_placeImage_deck m (γ := γ.symm) (fun a => γ.symm_apply_eq.2 (f a).symm) τ, ← e]
    exact (y _).trans (AbsoluteGrothendieck.ClassGroupPTorsion.ord_apply_eq_of_mem_iff γ.toRingEquiv (placeImage₄ γ.symm τ) τ (fun _ => Iff.rfl) z).ge)
  let t : T.F →ₗ[k] T.F := ∑ j ∈ range l, (γ ^ j).toLinearMap
  have ta (z) : t z = ∑ j ∈ range l, (γ ^ j) z := LinearMap.sum_apply _ _ _
  have := finiteDimensional_riemannRochSpace₂ K'
  have a := finrank_map_add_finrank_inf_ker₄ (RiemannRochSubmodule₅ K') t
  rw [show (RiemannRochSubmodule₅ K').map t = (RiemannRochSubmodule₅ K).map m.ψ.toLinearMap from le_antisymm ?_ ?_, ← (Submodule.equivMapOfInjective _ m.ψ.injective _).finrank_eq, v0_g p dx h G, v0_g p dx' h' G'] at a
  · rw [show TraceZeroRegularForms K' γ l = ↑(RiemannRochSubmodule₅ K' ⊓ LinearMap.ker t) from Set.ext fun z => and_congr (mem_riemannRochSpace _ _).symm (by rw [← ta]; rfl), dm, Submodule.span_eq]
    omega
  · rintro _ ⟨z, y, rfl⟩
    obtain ⟨a, e⟩ := tr z
    refine ⟨a, (pb a).1 (e ▸ sum_mem fun j _ => ?_), e.trans (ta z).symm⟩
    exact j.rec (motive := fun j => (γ ^ j) z ∈ RiemannRochSubmodule₅ K') y fun j i => by rw [pow_succ']; exact st _ i
  · rintro _ ⟨z, y, rfl⟩
    have fx (j : ℕ) : (γ ^ j) (m.ψ z) = m.ψ z := by rw [AlgEquiv.coe_pow]; exact Function.iterate_fixed (f z) j
    refine ⟨(l : k)⁻¹ • m.ψ z, Submodule.smul_mem _ _ ((pb z).2 y), ?_⟩
    rw [map_smul, ta]
    simp only [fx, sum_const, card_range, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ l0]
    rfl
theorem v0_of (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (tl : LayersOverTameLayer) (_ : InertiaProPTameLayersGood) (_ : ClassesAndPairing) : V0 := fun p hp X ζ U z n k _ ρ rc _ => (eventually_gt_atTop p).mono fun l pl hl H ⟨VH, HU, i⟩ s sU sH T d' r' K' R' h' => by
  obtain ⟨_, _, -⟩ := (rc_holds p).2 k ρ rc
  obtain ⟨na, vc, dx, -⟩ := X.gd
  have np : ¬ p ∣ l := fun o => pl.ne ((Nat.prime_dvd_prime_iff_eq hp.out hl).1 o)
  obtain ⟨o, ix, -⟩ := ly p X U.toOpenSubgroup l _ hl.ne_zero rfl
  let V : OpenNormalSubgroup X.P := ⟨⟨Lw U.toSubgroup l, o⟩, normal_levelKernel⟩
  have nV : ¬ p ∣ V.toSubgroup.index := fun e => by
    rw [← Subgroup.relIndex_mul_index (Lw_le_self (V := U.toSubgroup)), ix] at e
    exact (hp.out.dvd_mul.1 e).elim (fun e => np (hp.out.dvd_of_dvd_pow e)) n
  have t := (tl p X ζ V z nV).2
  obtain ⟨-, -, gn, ga, -⟩ := km p X U.toOpenSubgroup _ rfl
  obtain ⟨-, -, gn', ga', -⟩ := km p X ⟨H, Subgroup.isOpen_mono VH o⟩ _ rfl
  have gd := (t _ Lw_le_self).1
  obtain ⟨Y, d, r, R⟩ := reductionExists_of_reductionBasicStatement rc_holds p _ X.v X.D _ X.odd na vc _ _ gn dx gd.1 k ρ rc
  obtain ⟨xm, x1, -⟩ := gd.1.1
  have d1 : d (r X.x) = 1 := by rw [(R.1 _ xm _ xm x1 x1).2.2.2, dx, residueMap_one R]
  obtain ⟨K, h⟩ := (hs_holds p k Y d _ d1).2.1
  have rd := reductionDivisorsAndGenus_of rc_holds hs_holds rk_holds d0_holds reductionPointsAndForms_holds p _ X.v X.D
  have G := (rd _ X.odd na vc _ _ gn ga dx gd k ρ Y d r K rc R h).1
  have G' := (rd _ X.odd na vc _ _ gn' ga' dx (t _ VH).1 k ρ T d' r' K' rc R' h').1
  have le : fx (Qb p) X.T.af U.toSubgroup ≤ fx (Qb p) X.T.af H := IntermediateField.adjoin.mono _ _ _ fun _ m d k => m d (HU k)
  have ml (u w a) : X.T.af (u * w) a = X.T.af u (X.T.af w a) := by rw [map_mul]; rfl
  have kp (u) (m : u ∈ U.toSubgroup) (a) (b : a ∈ fx (Qb p) X.T.af H) : X.T.af u a ∈ fx (Qb p) X.T.af H ∧ X.v (X.T.af u a) = X.v a := ⟨(tower_mem_fixedField_iff X.T _ _).2 fun w y => by
    rw [← ml, ← mul_inv_cancel_left u (w * u), ml, (tower_mem_fixedField_iff X.T _ _).1 b _ (by simpa [mul_assoc] using mul_mem (VH (commutator_mem_levelKernel (inv_mem m) (HU y))) y)], (towerAction_mem_and_valuation_eq (t ⊤ le_top).2 u a ((t _ VH).2.1 b)).2⟩
  obtain ⟨ψ, e⟩ := exists_algHom_residueField_induced na vc rc R R' (.id _) (fun a m => ⟨le m, rfl⟩) fun _ => rfl
  obtain ⟨f, c⟩ := exists_algHom_residueField_induced na vc rc R' R' (X.T.af s) (kp s sU) (X.T.lin.1 s)
  let γ := AlgEquiv.ofBijective f ⟨f.injective, fun y => let ⟨a, m, b, w⟩ := R'.2.2 y; have q := kp _ (inv_mem sU) a m
    ⟨_, (c _ q.1 (q.2.le.trans b)).trans ((congrArg r' ((ml _ _ _).symm.trans (by rw [mul_inv_cancel, map_one]; rfl))).trans w)⟩⟩
  have cj (a) (m : a ∈ fx (Qb p) X.T.af H) (b : X.v a ≤ 1) (j : ℕ) : (γ ^ j) (r' a) = r' (X.T.af (s ^ j) a) := j.rec (by simp) fun j y => by
    have q := kp _ (pow_mem sU j) a m
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, y, ml]; exact c _ q.1 (q.2.le.trans b)
  have sl (a) (m : a ∈ fx (Qb p) X.T.af H) := (tower_mem_fixedField_iff X.T _ _).1 m _ (VH (pow_mem_levelKernel sU))
  rw [← Subgroup.relIndex_mul_index HU, i, mul_assoc] at G' ⊢
  have := v0_dim p ψ d1 (fun y => ?_) h h' G G' hl ((CharP.cast_eq_zero_iff k p l).not.2 np) (γ := γ) (AlgEquiv.ext fun y => ?_) (fun y => sH (mem_of_inertial_on_fixedField nV VH fun a m b => ?_)) (fun y => ?_) fun y => ?_
  · exact ⟨γ, c, by rw [Nat.sub_one_mul, ← Nat.mul_sub, Nat.eq_sub_of_add_eq this]⟩
  · obtain ⟨a, m, b, rfl⟩ := R.2.2 y
    have q := gd.1.2.2.2.2 a m
    rw [dx, map_one, mul_one] at q
    rw [e a m b, (R.1 a m a m b b).2.2.2, e _ q.1 (q.2.trans b)]
    exact (R'.1 a (le m) a (le m) b b).2.2.2
  · obtain ⟨a, m, b, rfl⟩ := R'.2.2 y
    rw [cj a m b, sl a m]; rfl
  · exact valuation_sub_lt_one_of_residueMap_eq R' na (kp s sU a m).1 m ((kp s sU a m).2.le.trans b) b ((c a m b).symm.trans (DFunLike.congr_fun y _))
  · obtain ⟨a, m, b, rfl⟩ := R.2.2 y
    rw [e a m b]
    exact (c a (le m) b).trans (congrArg r' ((tower_mem_fixedField_iff X.T _ _).1 m s sU))
  obtain ⟨a, m, b, rfl⟩ := R'.2.2 y
  have q (j : ℕ) := kp _ (pow_mem sU j) a m
  obtain ⟨w, y⟩ := residueMap_finset_sum R' na (range l) _ fun j => ⟨(q j).1, (q j).2.le.trans b⟩
  refine ⟨_, (e _ ((tower_mem_fixedField_iff X.T _ _).2 ?_) w).trans (y.trans (sum_congr rfl fun j _ => (cj a m b j).symm))⟩
  let B := (MulAction.stabilizer (RingAut X.T.KK) (∑ j ∈ range l, X.T.af (s ^ j) a)).comap X.T.af ⊓ U.toSubgroup
  have HB : H ≤ B := fun u y => ⟨(tower_mem_fixedField_iff X.T _ _).1 (sum_mem fun j _ => (q j).1) u y, HU y⟩
  have pr : (H.relIndex B * B.relIndex U.toSubgroup).Prime := by rwa [Subgroup.relIndex_mul_relIndex H B _ HB inf_le_right, i]
  refine fun u y => (Subgroup.relIndex_eq_one.1 ((Nat.prime_mul_iff.1 pr).resolve_right fun y => sH (Subgroup.relIndex_eq_one.1 y.2 (show s ∈ B from ⟨?_, sU⟩))).2 y).1
  show X.T.af s _ = _
  have := (sum_range_succ' (fun j => X.T.af (s ^ j) a) l).symm.trans (sum_range_succ _ l)
  rw [sl a m] at this
  simpa [pow_succ'] using this
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
