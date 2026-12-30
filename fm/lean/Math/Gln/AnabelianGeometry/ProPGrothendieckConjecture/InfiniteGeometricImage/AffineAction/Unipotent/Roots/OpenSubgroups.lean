import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Roots.OddPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Roots.UnipotentPower

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.C ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SO.U (Kb)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)}
theorem roots_on_open_subgroups_of_layers (ro : RootsMapOntoRoots) (rs : LongestWordsRestrictToLayer) (rt : SO.U.UnipotentRoots) (hG : ∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k ∧ HasMultiplier₂ k 1) (ju : LongLogWordsVanish (Y := Y) G) {k : ℕ} (k0 : k ≠ 0) (mx : Mx G k) (H : ∀ U, IsOpenCharacteristicSubgroup U → WordsVanishOnRootDuals G U k) : LogWordsPairRootsToZero G k := by
  intro V o w l y y' len rd rd' dy
  obtain ⟨O, le, cr⟩ := exists_cr_le_of_isOpen o
  have hf : IsZeroExtendedHom V (w.foldr (lg ·.1) l) := isForm_foldr_log hG o dy.1 w
  have inv : ∀ t ∈ G, lg t (w.foldr (lg ·.1) l) = 0 := fun t m => rc_top hG mx o dy.1 (w := ⟨t, m⟩ :: w) (by simp [len])
  have fb := (rs p Y G hG (unipotent_power_auxiliary hG ju) k k0 mx V O o cr le).2 _ (Submodule.subset_span ⟨w, l, y, len, rd, dy, rfl⟩)
  generalize w.foldr (lg ·.1) l = f at hf inv fb ⊢
  have z0 : ∀ g ∈ RootDualWordSpan G k O, ∀ z, IsRootDifference G O z → g z = 0 := fun g m z rz => Submodule.span_induction (p := fun g _ => g z = 0) (by
    rintro _ ⟨w, l, y, a, b, c, rfl⟩; exact H O cr w l y z a b rz c) rfl (fun _ _ _ _ a b => by simp [a, b]) (fun c _ _ a => by simp [a]) m
  obtain ⟨t, ht, r, c, i, j, -, kb, rtV, rfl⟩ := rd'
  by_cases hB : SaturatedLogarithmImage G V = V
  · exact form_eq_zero_on_saturatedLogarithmImage hf inv _ (hB.symm ▸ V.mul_mem (c i).2 (V.inv_mem (c j).2))
  obtain ⟨e, he, N, g⟩ := exists_pow_unipotent_fixes_log_ker hG ju cr ht
  have tn : t ^ p ^ e ∈ G := pow_mem ht _
  have ct : Continuous ⇑(t ^ p ^ e) := continuous_coe_pow (hG t ht).1.1 _
  have ke := Ke_of_Cr cr ct
  have kO : Kb O (t ^ p ^ e) (SaturatedLogarithmImage G O) := ⟨ct, fun y => ⟨ke.2 y, fun m => Subgroup.subset_closure ⟨O.mul_mem ((ke.2 y).2 m) (O.inv_mem m), fun l h z => by
    rw [h.2.2 _ ((ke.2 y).2 m) _ (O.inv_mem m), form_apply_inv h m, show l ((t ^ p ^ e) y) = l y from congrFun (he l h (z t ht)) y, add_neg_cancel]⟩⟩⟩
  have vp : SO.U.PrimePowerUnipotentOnLayers (t ^ p ^ e) := fun W cw => let ⟨j, _, N⟩ := exists_pow_unipotent_fixes_log_ker hG ju cw tn; ⟨j, N⟩
  obtain ⟨r', c', rtO⟩ := rt p Y O (SaturatedLogarithmImage G O) _ N cr.1 rc_st kO g vp
  have od : Odd (p ^ e) := (hp.out.odd_of_ne_two Y.odd).pow
  obtain ⟨R, -⟩ := ro p Y _ V O (SaturatedLogarithmImage G V) (SaturatedLogarithmImage G O) le (saturatedLogarithmImage_mono₂ hG cr.1 le) cr.1 rc_st rc_st vp N r r' (fun i => c i ^ p ^ e) c' g (relative_condition_pow kb _) kO (liesOverRationalPointOutside_odd_pow kb rtV od) rtO hB
  obtain ⟨a, ha⟩ := R i
  obtain ⟨b, hb⟩ := R j
  have q : ∀ (i : Fin r) a, ((c i ^ p ^ e : V) : Y.Q)⁻¹ * c' a ∈ SaturatedLogarithmImage G V → f (c' a) = (p ^ e : ℕ) * f (c i) := fun i a h => by
    have := form_eq_zero_on_saturatedLogarithmImage hf inv _ h
    rw [hf.2.2 _ (V.inv_mem (c i ^ p ^ e).2) _ (le (c' a).2), form_apply_inv hf (c i ^ p ^ e).2, Subgroup.coe_pow, SO.U.u_n hf (c i).2, nsmul_eq_mul] at this
    linear_combination this
  have zz := z0 _ fb (c' a * (c' b)⁻¹) ⟨_, tn, r', c', a, b, ⟨N, g⟩, kO, rtO, rfl⟩
  rw [Set.indicator_of_mem (show (c' a : Y.Q) * (c' b)⁻¹ ∈ (O : Set Y.Q) from O.mul_mem (c' a).2 (O.inv_mem (c' b).2)), Subgroup.coe_inv, hf.2.2 _ (le (c' a).2) _ (V.inv_mem (le (c' b).2)), form_apply_inv hf (le (c' b).2), q i a ha, q j b hb] at zz
  rw [Subgroup.coe_inv, hf.2.2 _ (c i).2 _ (V.inv_mem (c j).2), form_apply_inv hf (c j).2]
  exact (mul_eq_zero.1 (show ((p ^ e : ℕ) : ℂ_[p]) * (f (c i) + -f (c j)) = 0 by linear_combination zz)).resolve_left (Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero))
theorem rc_of (ro : RootsMapOntoRoots) (nd : CommonNodeExists) (rs : LongestWordsRestrictToLayer) (rt : SO.U.UnipotentRoots) (lf : LF) (ti : SmallFiniteOuterOrderInner) (nj : RCn) : MaximalWordsNonvanishingOnRoots := by
  intro p hp Y G s q U mo ju hG _ _ _ _ _ k mx
  have k0 : k ≠ 0 := by
    rintro rfl
    refine one_ne_zero ((Subgroup.relIndex_eq_one.2 fun t m => ?_).symm.trans mo.2.1)
    refine ti p Y t (hG t m).1 (hG _ (inv_mem m)).1 (lf p Y t (hG t m).1.1 fun O cr => ?_)
    obtain ⟨j, hj, -⟩ := exists_pow_unipotent_fixes_log_ker hG ju cr m
    exact ⟨p ^ j, pow_ne_zero _ hp.out.ne_zero, fun l h => hj l h (by_contra fun n => by
      have := (mx 1).2 ⟨O, cr, [⟨t, m⟩], l, rfl, h, n⟩
      omega)⟩
  refine ⟨k0, by_contra fun n => ?_⟩
  obtain ⟨x, hx⟩ := nd p Y G k hG (unipotent_power_auxiliary hG ju) k0 mx (roots_on_open_subgroups_of_layers ro rs rt hG ju k0 mx fun U cu => by_contra fun z => n ⟨U, cu, z⟩)
  exact mo.2.2.2 x (nj p Y G x (fun t m => (hG t m).1.1) hx)
end ProPGrothendieck.SO.A.U
