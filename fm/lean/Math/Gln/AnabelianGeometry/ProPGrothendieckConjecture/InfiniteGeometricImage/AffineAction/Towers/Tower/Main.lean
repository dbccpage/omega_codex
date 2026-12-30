import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Tower.NormalSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Tower.Equivariance

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.F ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {s : MulAut Y.Q} {O : Subgroup Y.Q}
theorem lg_iterate_indicator (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (o : IsOpen (O : Set Y.Q)) (m : ℕ) (l : Y.Q → ℂ_[p]) : (lg s)^[m] (Set.indicator O l) = Set.indicator O ((lg s)^[m] l) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, lg_indicator₂ hs o, Function.iterate_succ_apply']
theorem rootTowerProperties_of_weightCounting (fr : AffineActionFrame) (ro : RootsMapOntoRoots) (gr : FixingNormalSubgroupKillsImage) (ct : WeightCountingStatement) : RootTowerProperties := by
  intro p _ Y τ s q u tp hs ht nq k bk
  obtain ⟨k1, k2, k3⟩ := imageRootWeightZeroSubgroup_equivariant fr ro tp hs ht nq
  obtain ⟨hD, vu⟩ := zpowers_Sm_and_Hm_and_Vu tp hs ht nq
  have bn := fun {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {y} => mem_saturated_image_iff_log_kernel_forms_vanish tp hs ht nq o (y := y)
  refine ⟨⟨fun U o => ⟨affineTower_st, fun U' le o' y m => ?_⟩, k3⟩, k2, k1, fun U o => ?_, Fx_Xb_of_GR_CT hs ht tp.2.1 rfl bk (fr p Y τ s q u tp hs ht nq) gr ct⟩
  · have a := mem_imageRootWeightZeroSubgroup_iff.1 m
    refine mem_imageRootWeightZeroSubgroup_iff.2 ⟨le a.1, fun l w => ?_⟩
    rw [← Set.indicator_of_mem (show y ∈ (U' : Set Y.Q) from a.1) l]
    refine a.2 _ ⟨by rw [lg_indicator₂ ht o', w.1, Set.indicator_zero'], fun z r => Set.indicator_apply_eq_zero.2 fun _ => ?_, fun m => ?_⟩
    · exact (vanish_on_root_differences_iff ro hD vu o' le w.ho fun y b => ((bn o).1 b).2 l w.ho w.1).1 w.2.1 z r
    · obtain ⟨l', h', e⟩ := w.2.2 m
      exact ⟨_, (Ho_indicator_and_eq_zero_of_restrict h' o' le).1, by rw [e, lg_iterate_indicator hs o']⟩
  · obtain ⟨i, ke, N, lgN⟩ := (eventually_prime_pow_stabilizes_and_unipotent hD o vu (Subgroup.mem_zpowers (τ (ofAdd 1)))).exists
    have mκ : τ (ofAdd 1) ^ p ^ i ∈ zpowers (τ (ofAdd 1)) := Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    have kb := trivialMod_saturatedLogarithmImage mκ (hD _ mκ).1.1 ke ⟨N, lgN⟩
    have le : SaturatedLogarithmImage (zpowers (τ (ofAdd 1))) U ≤ ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s U := fun y b => mem_imageRootWeightZeroSubgroup_iff.2 ⟨((bn o).1 b).1, fun l w => ((bn o).1 b).2 l w.ho w.1⟩
    obtain ⟨r, c, rt⟩ := rootsOfFiniteOrder_of VirtuallySolubleAction.sectionsFoxVectorsFibres_holds (VirtuallySolubleAction.boundedFunctionRingProperties_of_noetherianFactorial VirtuallySolubleAction.boundedRingNoetherianFactorial_holds VirtuallySolubleAction.mk_holds) p Y U _ _ N o rk_st kb lgN (virtuallyUnipotent_of_forall_characteristic (hD _ mκ).1 (vu _ mκ))
    refine ⟨p ^ i, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, r, if h : 0 < r then c ⟨0, h⟩ else 1, ⟨kb.1, fun y => ⟨(kb.2 y).1, fun a => le ((kb.2 y).2 a)⟩⟩, fun k' ψ A a e cψ n z on => ?_⟩
    rw [rt k' ψ A a e cψ n (fun y m => z (le m)) on]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h : 0 < r := j.pos
    have : c j * (c ⟨0, h⟩)⁻¹ ∈ ψ.ker := z (show ((c j * (c ⟨0, h⟩)⁻¹ : U) : Y.Q) ∈ ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s U from
      mem_imageRootWeightZeroSubgroup_iff.2 ⟨(c j * (c ⟨0, h⟩)⁻¹).2, fun l w => w.2.1 _ ⟨_, mκ, r, c, j, ⟨0, h⟩, ⟨N, lgN⟩, kb, rt, rfl⟩⟩)
    rw [dif_pos h, ← inv_mul_cancel_right (c j) (c ⟨0, h⟩), map_mul, MonoidHom.mem_ker.1 this, one_mul]
end ProPGrothendieck.SO.A.B
