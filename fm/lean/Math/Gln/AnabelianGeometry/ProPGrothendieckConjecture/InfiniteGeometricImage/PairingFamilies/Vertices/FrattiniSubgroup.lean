import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.CommonPower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V U W : Subgroup Y.Q}
theorem continuous_monoidHom_of_form {A : Type} [AddCommGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom V l) {t : V →* Multiplicative A} (e : ∀ y : V, l y = (t y).toAdd) : Continuous t :=
  (continuous_ofAdd.comp (h.1.comp continuous_subtype_val)).congr fun y => by simp [e]
theorem exists_form_extending_continuous_hom {A : Type} [AddCommGroup A] [TopologicalSpace A] (o : IsOpen (V : Set Y.Q)) (t : V →* Multiplicative A) (c : Continuous t) : ∃ f : Y.Q → A, IsZeroExtendedHom V f ∧ ∀ y : V, f y = (t y).toAdd := by
  classical
  let L := fun y : Y.Q => if m : y ∈ V then (t ⟨y, m⟩).toAdd else 0
  have cL : Continuous fun y : V => L y := (continuous_toAdd.comp c).congr fun y => (dif_pos y.2 : L y = _).symm
  refine ⟨L, ⟨continuousOn_univ.1 (Set.union_compl_self (V : Set Y.Q) ▸ (continuousOn_iff_continuous_domRestrict.2 cL).union_of_isClosed
    (continuousOn_const.congr fun y m => dif_neg m) (V.isClosed_of_isOpen o) o.isClosed_compl), fun y m => dif_neg m, fun y a z b => ?_⟩, fun y => dif_pos y.2⟩
  simp only [L]
  rw [dif_pos a, dif_pos b, dif_pos (mul_mem a b)]
  exact congrArg toAdd (t.map_mul ⟨y, a⟩ ⟨z, b⟩)
theorem zmod_form_ext_of_generators {h} {x : Fin h ⊕ Fin h → V} (s : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {f f' : Y.Q → ZMod p} (a : IsZeroExtendedHom V f) (b : IsZeroExtendedHom V f') (e : ∀ i, f (x i) = f' (x i)) : f = f' := by
  obtain ⟨t, ht⟩ := exists_monoidHom_eq_form a
  obtain ⟨t', ht'⟩ := exists_monoidHom_eq_form b
  have q : IsPGroup p (Multiplicative (ZMod p)) := fun g => ⟨1, toAdd.injective (by simp [toAdd_pow])⟩
  have u := (s.2.2 (Multiplicative (ZMod p)) q (t ∘ x ∘ .inl) (t ∘ x ∘ .inr) ((ProSigmaSurfaceGroups.rel_comp_map t _ _).trans ((congrArg t s.2.1).trans t.map_one))).unique
    ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_monoidHom_of_form a ht), rfl, rfl⟩ ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_monoidHom_of_form b ht'), funext fun i => toAdd.injective ((ht' _).symm.trans ((e _).symm.trans (ht _))),
      funext fun i => toAdd.injective ((ht' _).symm.trans ((e _).symm.trans (ht _)))⟩
  exact funext fun y => (em (y ∈ V)).elim (fun m => (ht ⟨y, m⟩).trans ((congrArg (fun w : V →* _ => (w ⟨y, m⟩).toAdd) u).trans (ht' ⟨y, m⟩).symm)) fun m => (a.2.1 y m).trans (b.2.1 y m).symm
theorem exists_padicInt_form_lift_of_zmod_form (o : IsOpen (V : Set Y.Q)) {f : Y.Q → ZMod p} (a : IsZeroExtendedHom V f) : ∃ l : Y.Q → ℤ_[p], IsZeroExtendedHom V l ∧ ∀ y, f y = PadicInt.toZMod (l y) := by
  obtain ⟨h, x, L, s, b⟩ := exists_surface_generators_dual_basis Y o
  have hl : IsZeroExtendedHom V (∑ i, ((f (x i)).val : ℤ_[p]) • L i) := Ho_of_mem_span (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (b.1 i).1))
  refine ⟨_, hl, congrFun (zmod_form_ext_of_generators s a (f' := fun y => PadicInt.toZMod ((∑ i, ((f (x i)).val : ℤ_[p]) • L i) y)) ⟨v1_cm.comp hl.1, fun y m => by simp only [hl.2.1 y m, map_zero], fun u c v d => by simp only [hl.2.2 u c v d, map_add]⟩ fun j => ?_)⟩
  have := fun i => (b.1 i).2.2 j
  simp only [Function.comp_apply] at this
  simp [this]
def frattiniSubgroupOf (V : Subgroup Y.Q) : Subgroup Y.Q where
  carrier := {y | y ∈ V ∧ ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → f y = 0}
  mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun f h => by rw [h.2.2 _ a.1 _ b.1, a.2 f h, b.2 f h, add_zero]⟩
  one_mem' := ⟨one_mem _, fun f h => by simpa using h.2.2 1 (one_mem _) 1 (one_mem _)⟩
  inv_mem' := fun {y} a => ⟨inv_mem a.1, fun f h => by
    have z : f 1 = 0 := by simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
    have := h.2.2 y a.1 y⁻¹ (inv_mem a.1)
    rw [mul_inv_cancel, z, a.2 f h, zero_add] at this
    exact this.symm⟩
theorem subgroup_condition_frattiniSubgroupOf (cr : IsOpenCharacteristicSubgroup V) : IsOpenCharacteristicSubgroup (frattiniSubgroupOf V) := by
  obtain ⟨h, x, L, s, b⟩ := exists_surface_generators_dual_basis Y cr.1
  have : Finite {f : Y.Q → ZMod p // IsZeroExtendedHom V f} := .of_injective (fun f i => f.1 (x i)) fun f f' e => Subtype.ext (zmod_form_ext_of_generators s f.2 f'.2 (congrFun e))
  refine ⟨?_, fun k c y m => ⟨cr.2 k c y m.1, fun f hf => m.2 _ (isForm_comp_of_isOpenInvariant hf c (Ke_of_Cr cr c))⟩⟩
  rw [show ((frattiniSubgroupOf V : Subgroup Y.Q) : Set Y.Q) = (V : Set Y.Q) ∩ ⋂ f : {f : Y.Q → ZMod p // IsZeroExtendedHom V f}, f.1 ⁻¹' {0} from Set.ext fun y => and_congr_right fun _ => by simp]
  exact cr.1.inter (isOpen_iInter_of_finite fun f => (isOpen_discrete _).preimage f.2.1)
theorem exists_iterate_frattiniSubgroupOf_le (cw : IsOpenCharacteristicSubgroup W) : ∀ (m : ℕ) (V : Subgroup Y.Q), IsOpenCharacteristicSubgroup V → W.relIndex V = m → ∃ n, (frattiniSubgroupOf^[n]) V ≤ W := by
  have nm := normal_of_Cr cw
  have := W.quotient_finite_of_isOpen cw.1
  have := QuotientGroup.discreteTopology cw.1
  obtain ⟨e, he⟩ := Y.pro ⟨W, cw.1⟩
  have pn : IsPGroup p (Y.Q ⧸ W) := IsPGroup.of_card (n := e) he
  have ri : ∀ V : Subgroup Y.Q, W.relIndex V = Nat.card (V.map (QuotientGroup.mk' W)) := fun V => by
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V cr em
    by_cases le : V ≤ W
    · exact ⟨0, le⟩
    have lt : W.relIndex (frattiniSubgroupOf V) < m := by
      by_contra ge
      rw [← em, ri, ri, not_lt] at ge
      have eq := Subgroup.eq_of_le_of_card_ge (Subgroup.map_mono (fun y w => w.1 : frattiniSubgroupOf V ≤ V)) ge
      obtain ⟨y, hy, ny⟩ := SetLike.not_le_iff_exists.1 le
      obtain ⟨f, sf, -⟩ := exists_surjective_zmod_le_ker_of_isPGroup (G := V.map (QuotientGroup.mk' W)) (H := ⊥) (pn.to_subgroup _) fun o =>
        ny ((QuotientGroup.eq_one_iff y).1 (congrArg Subtype.val (Subgroup.mem_bot.1 (o.ge (Subgroup.mem_top (⟨_, y, hy, rfl⟩ : V.map (QuotientGroup.mk' W)))))))
      obtain ⟨φ, hφ, eφ⟩ := exists_form_extending_continuous_hom cr.1 (f.comp ((QuotientGroup.mk' W).subgroupMap V)) ((continuous_of_discreteTopology (f := f)).comp (show Continuous ((QuotientGroup.mk' W).subgroupMap V) from continuous_induced_rng.2
        (show Continuous fun y : V => ((y : Y.Q) : Y.Q ⧸ W) from QuotientGroup.continuous_mk.comp continuous_subtype_val)))
      obtain ⟨⟨_, u, hu, rfl⟩, w⟩ := sf (ofAdd 1)
      obtain ⟨z, hz, ez⟩ := eq.ge ⟨u, hu, rfl⟩
      have := (eφ ⟨z, hz.1⟩).symm.trans (hz.2 φ hφ)
      rw [MonoidHom.comp_apply, show (QuotientGroup.mk' W).subgroupMap V ⟨z, hz.1⟩ = ⟨_, u, hu, rfl⟩ from Subtype.ext ez, w] at this
      exact one_ne_zero this
    obtain ⟨n, hn⟩ := ih _ lt _ (subgroup_condition_frattiniSubgroupOf cr) rfl
    exact ⟨n + 1, hn⟩
theorem v4c_of (pa : IntersectionNumbers) : V4C := by
  rintro p _ Y F U cr ⟨a, ha, b, hb, z⟩
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  rw [pairing_zero_iff h cr.1] at z
  have ma : a ∈ U := by_contra fun m => z (u_off h cr.1 m b)
  have mb : b ∈ U := by_contra fun m => z ((u_ho h cr.1 ma).2.1 b m)
  by_contra no
  push Not at no
  have it : ∀ n, IsOpenCharacteristicSubgroup (frattiniSubgroupOf^[n] U) ∧ frattiniSubgroupOf^[n] U ≤ U := fun n => by
    induction n with
    | zero => exact ⟨cr, le_rfl⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨subgroup_condition_frattiniSubgroupOf ih.1, fun y m => ih.2 m.1⟩
  have cF : a * b * a⁻¹ * b⁻¹ ∈ F := mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  have cU : a * b * a⁻¹ * b⁻¹ ∈ U := mul_mem (mul_mem (mul_mem ma mb) (inv_mem ma)) (inv_mem mb)
  have c0 : ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l → l (a * b * a⁻¹ * b⁻¹) = 0 := fun l hl => by
    obtain ⟨t, e⟩ := exists_monoidHom_eq_form hl
    refine (e (⟨a, ma⟩ * ⟨b, mb⟩ * ⟨a, ma⟩⁻¹ * ⟨b, mb⟩⁻¹)).trans ?_
    simp only [t.map_mul, t.map_inv, toAdd_mul, toAdd_inv]
    ring
  have c1 : a * b * a⁻¹ * b⁻¹ ≠ 1 := fun e => z (u_cm h cr.1 (commutatorElement_eq_one_iff_commute.1 e))
  generalize a * b * a⁻¹ * b⁻¹ = c at cF cU c0 c1
  obtain ⟨ta, ea⟩ := exists_monoidHom_eq_form (u_ho h cr.1 ma)
  obtain ⟨tb, eb⟩ := exists_monoidHom_eq_form (u_ho h cr.1 mb)
  have key : ∀ n, c ∈ frattiniSubgroupOf^[n] U ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom (frattiniSubgroupOf^[n] U) l → l c = 0 := fun n => by
    induction n with
    | zero => exact ⟨cU, c0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have cV : c ∈ frattiniSubgroupOf (frattiniSubgroupOf^[n] U) := ⟨ih.1, fun f hf => by obtain ⟨l, hl, e⟩ := exists_padicInt_form_lift_of_zmod_form (it n).1.1 hf; rw [e, ih.2 l hl, map_zero]⟩
      refine ⟨cV, fun l hl => by_contra fun lc => ?_⟩
      have c' := it (n + 1)
      rw [Function.iterate_succ_apply'] at c'
      obtain ⟨N, N0, pw⟩ := exists_common_pow_conj_mem_of_isOpen c'.1.1
      obtain ⟨tl, el⟩ := exists_monoidHom_eq_form hl
      have ci : Continuous (Subgroup.inclusion c'.2) := continuous_induced_rng.2 continuous_subtype_val
      have aN : a ^ N ∈ frattiniSubgroupOf (frattiniSubgroupOf^[n] U) := by simpa using pw a 1
      have bN : b ^ N ∈ frattiniSubgroupOf (frattiniSubgroupOf^[n] U) := by simpa using pw b 1
      refine no _ c'.2 c'.1 ⟨![⟨_, aN⟩, ⟨_, bN⟩, ⟨c, cV⟩], ![ta.comp (Subgroup.inclusion c'.2), tb.comp (Subgroup.inclusion c'.2), tl], fun i => ?_, ?_⟩
      · fin_cases i
        exacts [⟨pow_mem ha N, (continuous_monoidHom_of_form (u_ho h cr.1 ma) ea).comp ci⟩, ⟨pow_mem hb N, (continuous_monoidHom_of_form (u_ho h cr.1 mb) eb).comp ci⟩, ⟨cF, continuous_monoidHom_of_form hl el⟩]
      · have v : ∀ (x : Y.Q) (mx : x ∈ U) (t : U →* Multiplicative ℤ_[p]), (∀ y : U, I U x y = (t y).toAdd) → ∀ (w) (mw : w ∈ frattiniSubgroupOf (frattiniSubgroupOf^[n] U)), (t.comp (Subgroup.inclusion c'.2) ⟨w, mw⟩).toAdd = I U x w :=
          fun x mx t e w mw => (e ⟨w, c'.2 mw⟩).symm
        have s : ∀ x, I U x x = 0 := fun x => self_eq_neg.1 ((h U cr.1).2.1 x x)
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, v a ma ta ea, v b mb tb eb, ← el, u_n (u_ho h cr.1 ma) ma, u_n (u_ho h cr.1 ma) mb,
          u_n (u_ho h cr.1 mb) ma, u_n (u_ho h cr.1 mb) mb, s, c0 _ (u_ho h cr.1 ma), c0 _ (u_ho h cr.1 mb), (h U cr.1).2.1 b a]
        simp [N0, z, lc]
  obtain ⟨W, cw, sub⟩ := exists_Cr_subset_of_isOpen Y (W := {c}ᶜ) isOpen_compl_singleton (Ne.symm c1)
  obtain ⟨n, le⟩ := exists_iterate_frattiniSubgroupOf_le cw _ U cr rfl
  exact sub (le (key n).1) rfl
end ProPGrothendieck.SO.U
