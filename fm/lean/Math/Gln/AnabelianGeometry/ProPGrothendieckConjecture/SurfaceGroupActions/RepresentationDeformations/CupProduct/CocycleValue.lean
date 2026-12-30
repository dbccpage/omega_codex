import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.BallQuotientTorsion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem cv_eq_zero_of_rel_eq_one {D : Type} [AddCommGroup D] (t : ∀ y : D, ∃ k, p ^ k • y = 0) (c : X.Q → X.Q → D) (l : IsLocallyConstant c.uncurry) (h : ccN c) (z : cv c X.a X.b = 0)
    {u v : Fin X.g → X.Q} (r : rel u v = 1) : cv c u v = 0 := by
  obtain ⟨N, o, nn, e⟩ := cc_lc _ l
  have := l.range_finite.to_subtype
  let A := AddSubgroup.closure (Set.range c.uncurry)
  have tA : ∀ y : A, ∃ k, p ^ k • y = 0 := fun y => (t y).imp fun _ e => Subtype.ext e
  have : Finite A := AddCommGroup.finite_of_fg_isAddTorsion A fun y => let ⟨k, e⟩ := tA y; isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos (Fact.out : p.Prime).pos k, e⟩
  obtain ⟨m, hm⟩ := X.pro N o nn
  have pN : IsPGroup p (X.Q ⧸ N) := .of_card hm
  have : Finite (X.Q ⧸ N) := Nat.finite_of_card_ne_zero (hm.trans_ne (pow_pos (Fact.out : p.Prime).pos m).ne')
  let d : X.Q ⧸ N → X.Q ⧸ N → A := fun x y => ⟨c x.out y.out, AddSubgroup.subset_closure ⟨(_, _), rfl⟩⟩
  have dc : ∀ x y : X.Q, (d x y).1 = c x y := fun x y => by
    obtain ⟨a, s⟩ := QuotientGroup.mk_out_eq_mul N x
    obtain ⟨b, w⟩ := QuotientGroup.mk_out_eq_mul N y
    exact (congrArg₂ c s w).trans (e x y a a.2 b b.2)
  have hd : ccN d := ⟨by rintro ⟨x⟩ ⟨y⟩ ⟨w⟩; exact Subtype.ext ((congrArg₂ (· + ·) (dc x y) (dc (x * y) w)).trans ((h.1 x y w).trans (congrArg₂ (· + ·) (dc x (y * w)) (dc y w)).symm)),
    by rintro ⟨x⟩; exact ⟨Subtype.ext ((dc 1 x).trans (h.2 x).1), Subtype.ext ((dc x 1).trans (h.2 x).2)⟩⟩
  have k : ∀ a b : Fin X.g → X.Q, (cv d (QuotientGroup.mk' N ∘ a) (QuotientGroup.mk' N ∘ b)).1 = cv c a b := fun a b => by
    rw [cv_comp_monoidHom]; exact (map_cv_addMonoidHom A.subtype _ a b).trans (congrArg (cv · a b) (funext₂ dc))
  have : Finite (ccE d hd) := inferInstanceAs (Finite (A × _))
  have pw : ∀ x : ccE d hd, ccS hd x = 1 → ∀ j, (ccU hd (x ^ j)).1 = j • (ccU hd x).1 := fun x s j => by
    induction j with
    | zero => rw [pow_zero, zero_smul]; rfl
    | succ j i => rw [pow_succ, cc_mul, i, show (ccU hd x).2 = 1 from s, (hd.2 _).2, add_zero, succ_nsmul]
  have pE : IsPGroup p (ccE d hd) := fun x => by
    obtain ⟨i, s⟩ := pN (ccS hd x)
    rw [← map_pow] at s
    obtain ⟨j, w⟩ := tA (ccU hd (x ^ p ^ i)).1
    exact ⟨i + j, by rw [pow_add, pow_mul]; exact cc_ext hd ((pw _ s _).trans w) ((map_pow (ccS hd) _ _).trans (by rw [s, one_pow]; rfl))⟩
  have rN : rel (QuotientGroup.mk' N ∘ X.a) (QuotientGroup.mk' N ∘ X.b) = 1 := by rw [← ProSigmaSurfaceGroups.map_surfaceRel, X.sf.2.1, map_one]
  obtain ⟨f, ⟨f1, f2, f3⟩, -⟩ := X.sf.2.2 _ pE (fun i => ccK hd (0, X.a i)) (fun i => ccK hd (0, X.b i))
    (cc_ext hd ((cc_rel hd _ _).trans (Subtype.ext ((k _ _).trans z))) ((cc_rels hd _ _).trans rN))
  have s : (ccS hd).comp f = QuotientGroup.mk' N := (X.sf.2.2 _ pN _ _ rN).unique ⟨f1.comp (ccS hd), congrArg (ccS hd ∘ ·) f2, congrArg (ccS hd ∘ ·) f3⟩ ⟨ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N o, rfl, rfl⟩
  have w := cc_rel hd (f ∘ u) (f ∘ v)
  rw [← ProSigmaSurfaceGroups.map_surfaceRel, r, map_one] at w
  rw [← k, ← s]
  exact (congrArg Subtype.val w).symm
theorem cc : SecondCohomologyAction := by
  intro p _ X c k h e
  obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one X.sf
  have zc : Continuous (zC p) := (continuous_algebraMap _ _).comp continuous_subtype_val
  let d := fun x y => c x y - c 1 1 - cv c X.a X.b * (zC p (l x).toAdd * zC p (m y).toAdd)
  have s : ∀ u v : Fin X.g → X.Q, cv d u v = cv c u v - cv c X.a X.b * zC p (om p u v l m) := fun u v => by
    simp only [om, map_sum, Finset.mul_sum]
    rw [cv, cv.eq_1 c u v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [d, B.cm, map_mul, map_inv, map_sub, mul_inv_cancel_comm, mul_inv_cancel, toAdd_one, map_zero]
    ring
  have n : ccN d := ⟨fun x y z => by simp only [d, map_mul, toAdd_mul, map_add]; linear_combination h x y z, fun x => by
    have a := h 1 1 x
    have b := h x 1 1
    simp only [mul_one, one_mul] at a b
    simp only [d, map_one, toAdd_one, map_zero]
    exact ⟨by linear_combination -a, by linear_combination b⟩⟩
  have dk : Continuous d.uncurry := (k.sub continuous_const).sub (((zc.comp (cl.comp continuous_fst)).mul (zc.comp (cm.comp continuous_snd))).const_mul _)
  have z : cv d (X.κ e ∘ X.a) (X.κ e ∘ X.b) = 0 := norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε ε0 => by
    have := QuotientAddGroup.discreteTopology (cc_open (p := p) ε ε0)
    let φ := QuotientAddGroup.mk' (ccB (p := p) ε ε0)
    refine (QuotientAddGroup.eq_zero_iff (N := ccB ε ε0) _).1 ((map_cv_addMonoidHom φ _ _ _).trans (cv_eq_zero_of_rel_eq_one (cc_tor ε ε0) (fun x y => φ (d x y)) ((IsLocallyConstant.iff_continuous _).2 (QuotientAddGroup.continuous_mk.comp dk))
      ⟨fun x y z => by simp only [← map_add, n.1 x y z], fun x => by simp only [n.2, map_zero, and_self]⟩ (by rw [← map_cv_addMonoidHom, s, o, map_one, mul_one, sub_self, map_zero]) ?_))
    exact (ProSigmaSurfaceGroups.map_surfaceRel (X.κ e).toMonoidHom _ _).symm.trans (by rw [X.sf.2.1, map_one]))
  rw [s, X.h2 e l m cl cm, o, mul_one] at z
  linear_combination z
end ProPGrothendieck.SurfaceGroupOuterActions.B
