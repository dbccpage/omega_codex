import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootTower.RootEquivariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter ProPGrothendieck.SO.F ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {k : ℕ} {U U' : Subgroup Y.Q}
theorem tw_p0 (i : ℕ) : ((p ^ i : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero i (Fact.out : p.Prime).ne_zero)
theorem tw_df {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) {x y : Y.Q} (a : x ∈ U) (b : y ∈ U) : l (x * y⁻¹) = l x - l y := by
  rw [h.2.2 x a _ (inv_mem b), form_apply_inv h b, sub_eq_add_neg]
theorem form_apply_pow {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) {x : Y.Q} (a : x ∈ U) (n : ℕ) : l (x ^ n) = n * l x := by rw [u_n h a, nsmul_eq_mul]
variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (mx : Mx D k) (o : IsOpen (U : Set Y.Q))
include hD mx o
theorem tw_mem {y : Y.Q} : y ∈ SaturatedRootWordKernelSum D k U ↔ y ∈ U ∧ ∀ f ∈ LongestWordImages D k U, (∀ z, IsRootDifference D U z → f z = 0) → f y = 0 := by
  have H := fun f (m : f ∈ LongestWordImages D k U) => (form_and_eq_zero_of_mem_longestWordImages hD o mx m).1
  refine ⟨fun m => ?_, fun h => Subgroup.subset_closure h⟩
  induction m using Subgroup.closure_induction with
  | mem y h => exact h
  | one => exact ⟨U.one_mem, fun f m _ => form_apply_one_eq_zero (H f m)⟩
  | mul x y _ _ a b => exact ⟨U.mul_mem a.1 b.1, fun f m z => by rw [(H f m).2.2 x a.1 y b.1, a.2 f m z, b.2 f m z, add_zero]⟩
  | inv x _ a => exact ⟨U.inv_mem a.1, fun f m z => by rw [form_apply_inv (H f m) a.1, a.2 f m z, neg_zero]⟩
theorem tw_st : IsSaturatedLatticePreimage U (SaturatedRootWordKernelSum D k U) := fun y =>
  ⟨fun m => ⟨((tw_mem hD mx o).1 m).1, fun _ _ z => z y m⟩, fun ⟨u, h⟩ => (tw_mem hD mx o).2 ⟨u, fun f m z => h f (form_and_eq_zero_of_mem_longestWordImages hD o mx m).1 fun b q => ((tw_mem hD mx o).1 q).2 f m z⟩⟩
theorem saturatedLogarithmImage_le_saturatedRootWordKernelSum : SaturatedLogarithmImage D U ≤ SaturatedRootWordKernelSum D k U := fun y m => (tw_mem hD mx o).2 ⟨(mem_saturatedLogarithmImage_iff.1 m).1, fun _ a _ => (form_and_eq_zero_of_mem_longestWordImages hD o mx a).2 y m⟩
theorem rootDifference_mem_saturatedRootWordKernelSum {z : Y.Q} (h : IsRootDifference D U z) : z ∈ SaturatedRootWordKernelSum D k U := (tw_mem hD mx o).2 ⟨by
  obtain ⟨_, _, _, c, i, j, _, _, _, rfl⟩ := h
  exact mul_mem (c i).2 (inv_mem (c j).2), fun _ _ a => a z h⟩
variable (vu : IsVirtuallyUnipotentOnLayers D) (rt : UnipotentRoots)
include vu rt
theorem roots_eq_mod_saturatedRootWordKernelSum {t : MulAut Y.Q} (m : t ∈ D) : ∃ n ≠ 0, ∃ (r : ℕ) (c : U), Kb U (t ^ (n : ℕ)) (SaturatedRootWordKernelSum D k U) ∧ SO.U.HasRootsOnCharacters U (t ^ n) (SaturatedRootWordKernelSum D k U) fun _ : Fin r => c := by
  obtain ⟨i, e, g⟩ := (eventually_prime_pow_stabilizes_and_unipotent hD o vu m).exists
  have mT := pow_mem m (p ^ i)
  have kb := trivialMod_saturatedLogarithmImage mT (hD _ mT).2.1 e g
  obtain ⟨r, c, hc⟩ := rt p Y U _ _ _ o rk_st kb g.choose_spec (virtuallyUnipotent_of_forall_characteristic (hD _ mT).1 (vu _ mT))
  refine ⟨p ^ i, pow_ne_zero i (Fact.out : p.Prime).ne_zero, r, if h : 0 < r then c ⟨0, h⟩ else 1, trivialMod_mono (saturatedLogarithmImage_le_saturatedRootWordKernelSum hD mx o) kb, fun k' ψ A a e' cψ n z on => ?_⟩
  rw [liesOverRationalPointOutside_mono (saturatedLogarithmImage_le_saturatedRootWordKernelSum hD mx o) hc k' ψ A a e' cψ n z on]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [dif_pos j.pos]
  have : ψ (c j * (c ⟨0, j.pos⟩)⁻¹) = 1 := z (show ((c j * (c ⟨0, j.pos⟩)⁻¹ : U) : Y.Q) ∈ SaturatedRootWordKernelSum D k U from rootDifference_mem_saturatedRootWordKernelSum hD mx o ⟨_, mT, r, c, j, ⟨0, j.pos⟩, g, kb, hc, rfl⟩)
  rw [← inv_mul_cancel_right (c j) (c ⟨0, j.pos⟩), map_mul, this, one_mul]
variable (ro : RootsMapOntoRoots)
include ro
theorem tw_dn (o' : IsOpen (U' : Set Y.Q)) (le : U' ≤ U) {f : Y.Q → ℂ_[p]} (m : f ∈ LongestWordImages D k U) (f0 : ∀ z, IsRootDifference D U z → f z = 0) {z : Y.Q} (hz : IsRootDifference D U' z) : f z = 0 := by
  obtain ⟨t, tD, r', c', a, b, g', kb', rt', rfl⟩ := hz
  obtain ⟨hf, fB⟩ := form_and_eq_zero_of_mem_longestWordImages hD o mx m
  have ma := le (c' a).2
  have mb := le (c' b).2
  by_cases eB : SaturatedLogarithmImage D U = U
  · exact fB _ (eB.ge (mul_mem ma (inv_mem mb)))
  obtain ⟨i, eU, gU⟩ := (eventually_prime_pow_stabilizes_and_unipotent hD o vu tD).exists
  have mT := pow_mem tD (p ^ i)
  have eU' : IsOpenInvariant (t ^ p ^ i) U' := IsOpenInvariant.pow ⟨o', fun y => (kb'.2 y).1⟩ _
  obtain ⟨-, ⟨r, c, hc⟩, rel⟩ := rk_tr hD o' vu rt ro le mT eU' eU (rk_lp g' _)
  have hc' : SO.U.HasRootsOnCharacters U' (t ^ p ^ i) (SaturatedLogarithmImage D U') fun j => c' j ^ p ^ i := by simpa using liesOverRationalPointOutside_pow_mul_conj o' kb' rt' (p ^ i) 1
  obtain ⟨-, dn⟩ := rel r r' c _ hc hc' eB
  obtain ⟨ia, ha⟩ := dn a
  obtain ⟨ib, hb⟩ := dn b
  have z0 := f0 _ ⟨_, mT, r, c, ia, ib, gU, trivialMod_saturatedLogarithmImage mT (hD _ mT).2.1 eU gU, hc, rfl⟩
  have za := fB _ ha
  have zb := fB _ hb
  simp only [InvMemClass.coe_inv] at z0 ⊢
  rw [tw_df hf (c ia).2 (c ib).2] at z0
  rw [hf.2.2 _ (inv_mem (c ia).2) _ (by simpa using pow_mem ma _), form_apply_inv hf (c ia).2] at za
  rw [hf.2.2 _ (inv_mem (c ib).2) _ (by simpa using pow_mem mb _), form_apply_inv hf (c ib).2] at zb
  simp only [SubgroupClass.coe_pow] at za zb
  rw [form_apply_pow hf ma] at za
  rw [form_apply_pow hf mb] at zb
  rw [tw_df hf ma mb]
  exact sub_eq_zero.2 (mul_left_cancel₀ (tw_p0 i) (by linear_combination za - zb + z0))
end ProPGrothendieck.SO.A
