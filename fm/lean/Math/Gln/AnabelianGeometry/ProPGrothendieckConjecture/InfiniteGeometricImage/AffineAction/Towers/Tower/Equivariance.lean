import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Multiplier.FormsOnRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.CommutingKernels

namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {s t k : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u q' : ℤ_[p]ˣ} {V : Subgroup Y.Q}
variable (t s V) in
def isTowerDefiningForm (l : Y.Q → ℂ_[p]) : Prop := lg t l = 0 ∧ (∀ z, IsRootDifference (.zpowers t) V z → l z = 0) ∧ ∀ n, ∃ l', IsZeroExtendedHom V l' ∧ l = (lg s)^[n] l'
theorem exists_lg_eq_of_isTowerDefiningForm (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (o : IsOpen (V : Set Y.Q)) {L : ℂ_[p]} (f : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → lg t (lg s l) - lg s (lg t l) = L • lg t l ∧ ∀ y, IsRootDifference (.zpowers t) V y → lg t l = 0 → lg s l y = L * l y)
    {l} (h : isTowerDefiningForm s t V l) : ∃ l', isTowerDefiningForm s t V l' ∧ lg s l' = l := by
  obtain ⟨S, e, -⟩ := exists_log_end_formSubmodule hs o
  obtain ⟨T, e', -⟩ := exists_log_end_formSubmodule ht o
  have := finiteDimensional_formSubmodule (p := p) o
  have it : ∀ n l, ((S ^ n) l).1 = (lg s)^[n] l := fun n l => by rw [Module.End.pow_apply]; exact Function.Semiconj.iterate_right (f := Subtype.val) e n l
  let W := (T.ker ⊓ ⨅ z ∈ {z | IsRootDifference (.zpowers t) V z}, (LinearMap.proj z ∘ₗ (formSubmodule V).subtype).ker) ⊓ ⨅ n, (S ^ n).range
  have w : ∀ l, l ∈ W ↔ lg t l.1 = 0 ∧ (∀ z, IsRootDifference (.zpowers t) V z → l.1 z = 0) ∧ ∀ n, ∃ l', IsZeroExtendedHom V l' ∧ l.1 = (lg s)^[n] l' := fun l => by
    simp only [W, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, e', it, and_assoc, Subtype.exists, exists_prop, eq_comm (a := l.1)]; rfl
  have st : ∀ l ∈ W, S l ∈ W := fun l n => let ⟨n1, n2, n3⟩ := (w l).1 n; (w _).2 (e l ▸ ⟨by simpa [n1, log_zero_form] using (f l l.2).1, fun z r => by rw [(f l l.2).2 z r n1, n2 z r, mul_zero],
    fun i => let ⟨l', k, g⟩ := n3 i; ⟨_, log_form_isForm hs o k, by rw [g, ← Function.iterate_succ_apply, Function.iterate_succ_apply']⟩⟩)
  obtain ⟨⟨l', k⟩, g⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (S.restrict st)).2 fun l z => Subtype.ext (Submodule.disjoint_def.1 S.isCompl_iSup_ker_pow_iInf_range_pow.disjoint _
    (Submodule.mem_iSup_of_mem 1 (by simpa using congrArg Subtype.val z)) l.2.2)) ⟨⟨l, (h.2.2 0).elim fun _ k => k.2 ▸ k.1⟩, (w _).2 h⟩
  exact ⟨l', (w _).1 k, (e _).symm.trans (congrArg (·.1.1) g)⟩
theorem Ho_of_isTowerDefiningForm {l} (h : isTowerDefiningForm s t V l) : IsZeroExtendedHom V l := (h.2.2 0).elim fun _ k => k.2 ▸ k.1
theorem mem_Xb_iff {y} : y ∈ ImageRootWeightZeroSubgroup t s V ↔ y ∈ V ∧ ∀ l, isTowerDefiningForm s t V l → l y = 0 := by
  simpa only [ImageRootWeightZeroSubgroup, isTowerDefiningForm, and_imp, Set.mem_setOf_eq] using rk_cl (S := {l | isTowerDefiningForm s t V l}) (fun _ => Ho_of_isTowerDefiningForm) (y := y)
variable (fr : AffineActionFrame) (ro : RootsMapOntoRoots) (tp : IsInfiniteTwistedPairMultiplier τ s q u) (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (nq : ‖(q : ℤ_[p]) - 1‖ < 1)
include fr ro tp hs ht nq
theorem Ks_Xb_of_lg_comp (c : Continuous k) (a : ∀ z, ∃ d, k * τ (ofAdd z) * k⁻¹ = conj d * τ (ofAdd (q' * z))) (b : ∀ W, IsOpenCharacteristicSubgroup W → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom W l → lg (τ (ofAdd 1)) l = 0 → lg (τ (ofAdd 1)) (l ∘ k) = 0 ∧ lg s (l ∘ k) = lg s l ∘ k) :
    PreservesSubgroupFamily (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) k := fun U o y m => by
  obtain ⟨V, e, mm⟩ : ∃ V, U.map k.toMonoidHom = V ∧ ∀ y, k y ∈ V ↔ y ∈ U := ⟨_, rfl, fun _ => Subgroup.mem_map_iff_mem k.injective⟩
  have oV : IsOpen (V : Set Y.Q) := by convert o.preimage (continuous_inv_mulAut_of_t2 c) using 1; exact Set.ext fun y => by simpa using mm (k⁻¹ y)
  have ho : ∀ {l : Y.Q → ℂ_[p]}, IsZeroExtendedHom V l → IsZeroExtendedHom U (l ∘ k) := fun h => ⟨h.1.comp c, fun y n => h.2.1 _ (mt (mm y).1 n), fun x i y j => by simp [h.2.2 _ ((mm x).2 i) _ ((mm y).2 j)]⟩
  obtain ⟨W, le, cr⟩ := exists_cr_le_of_isOpen (U := U ⊓ V) (o.inter oV)
  have kW := Ke_of_Cr cr c
  obtain ⟨l1, l2⟩ := le_inf_iff.1 le
  have ik : ∀ l : Y.Q → ℂ_[p], Set.indicator W l ∘ k = Set.indicator W (l ∘ k) := fun l => funext fun y => by by_cases n : y ∈ W <;> simp [n, kW.2]
  have z0 : ∀ {l : Y.Q → ℂ_[p]}, lg (τ (ofAdd 1)) l = 0 → lg (τ (ofAdd 1)) (Set.indicator W l) = 0 := fun z => by rw [lg_indicator₂ ht cr.1, z, Set.indicator_zero']
  have b' : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → lg (τ (ofAdd 1)) l = 0 → lg (τ (ofAdd 1)) (l ∘ k) = 0 ∧ lg s (l ∘ k) = lg s l ∘ k := fun l h z => by
    have := b W cr _ (Ho_indicator_and_eq_zero_of_restrict h cr.1 l2).1 (z0 z)
    rw [ik, lg_indicator₂ ht cr.1, lg_indicator₂ hs cr.1, lg_indicator₂ hs cr.1, ik] at this
    exact ⟨(Ho_indicator_and_eq_zero_of_restrict (log_form_isForm ht o (ho h)) cr.1 l1).2 fun y n => by simpa [n] using congrFun this.1 y, hom_eq_of_eq_on_open_subgroup cr.1 l1 (log_form_isForm hs o (ho h)) (ho (log_form_isForm hs oV h)) fun y n => by simpa [n] using congrFun this.2 y⟩
  have bn := fun {U} o {y} => mem_saturated_image_iff_log_kernel_forms_vanish tp hs ht nq (U := U) o (y := y)
  have rd := fun {U l} le h z => vanish_on_root_differences_iff (U := U) (x := l) ro (zpowers_Sm_and_Hm_and_Vu tp hs ht nq).1 (zpowers_Sm_and_Hm_and_Vu tp hs ht nq).2 cr.1 le h fun _ n => ((bn (Subgroup.isOpen_mono le cr.1)).1 n).2 l h z
  refine e ▸ mem_Xb_iff.2 ⟨(mm y).2 (mem_Xb_iff.1 m).1, fun l h => (mem_Xb_iff.1 m).2 (l ∘ k) ⟨(b' l (Ho_of_isTowerDefiningForm h) h.1).1, (rd l1 (ho (Ho_of_isTowerDefiningForm h)) (b' l (Ho_of_isTowerDefiningForm h) h.1).1).2 ?_, fun n => ?_⟩⟩
  swap
  · induction n generalizing l with
    | zero => exact ⟨_, ho (Ho_of_isTowerDefiningForm h), rfl⟩
    | succ n i =>
      obtain ⟨l, h', rfl⟩ := exists_lg_eq_of_isTowerDefiningForm hs ht oV ((fr p Y τ s q u tp hs ht nq).2.2.2 V oV) h
      exact (i l h').imp fun l' g => ⟨g.1, by rw [Function.iterate_succ_apply', ← g.2, (b' l (Ho_of_isTowerDefiningForm h') h'.1).2]⟩
  rintro _ ⟨_, ⟨z, rfl⟩, r, x, i, j, g, kb, R, rfl⟩
  have h1 := (Ho_indicator_and_eq_zero_of_restrict (Ho_of_isTowerDefiningForm h) cr.1 l2).1
  have h2 : ∀ w ∈ SaturatedLogarithmImage _ W, _ := fun w n => ((bn cr.1).1 n).2 _ h1 (z0 h.1)
  refine (Set.indicator_of_mem ((kW.2 _).2 (x i * (x j)⁻¹).2) l).symm.trans ?_
  by_cases ne : SaturatedLogarithmImage (.zpowers (τ (ofAdd 1))) W = W
  · exact h2 _ (ne.ge ((kW.2 _).2 (x i * (x j)⁻¹).2))
  have := normal_of_Cr cr
  have : W.FiniteIndex := have := W.quotient_finite_of_isOpen cr.1; Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨d, ed⟩ := a z
  obtain ⟨M, M0, f, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr (continuous_line_element tp (ofAdd (q' * z))))
  obtain ⟨w, hw⟩ := t1_c1 (τ (ofAdd (q' * z))) d M
  obtain ⟨v, n, hv⟩ := t1_c2 f w W.index
  have R' := liesOverRationalPointOutside_pow_mul_conj cr.1 kb R (M * W.index) 1
  simp only [OneMemClass.coe_one, map_one, mul_one] at R'
  choose φ hφ using permutes_roots_up_to_factor (τ := τ.comp (AddMonoidHom.mulRight ((M * W.index : ℕ) * z : ℤ_[p])).toMultiplicative) (q := q') cr.1 rk_st ne (tp.1.comp (Continuous.prodMap (continuous_mul_const (M := ℤ_[p]) _) continuous_id))
    (by simp only [line_generator_zpow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]; exact congrArg (τ ∘ ofAdd) (one_mul _)) c kW (fun w n => (bn cr.1).2 ⟨(kW.2 w).2 ((bn cr.1).1 n).1, fun l h z => ((bn cr.1).1 n).2 _ (isForm_comp_of_isOpenInvariant h c kW) (b W cr l h z).1⟩)
    (mul_mem (W.pow_index_mem w) n) (by
      rw [← conj_pow]; beta_reduce; rw [line_generator_zpow, ed, pow_mul, hw, hv, ← pow_mul, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_left_comm]; rfl) (trivialOnQuotient_pow kb _) R'
  have y0 := (Set.indicator_of_mem (x (φ i) * (x (φ j))⁻¹).2 l).trans ((rd l2 (Ho_of_isTowerDefiningForm h) h.1).1 h.2.1 _ ⟨_, ⟨z, rfl⟩, r, x, φ i, φ j, g, kb, R, rfl⟩)
  have y1 := fun i => hφ i _ h1 h2
  have k2 := fun i => (kW.2 _).2 (x i).2
  simp only [Subgroup.coe_pow, map_pow, u_n h1 (k2 _), u_n h1 (x _).2, nsmul_eq_mul] at y1
  rw [Subgroup.coe_mul, Subgroup.coe_inv] at y0 ⊢
  rw [h1.2.2 _ (x _).2 _ (inv_mem (x _).2), form_apply_inv h1 (x _).2] at y0
  rw [map_mul, map_inv, h1.2.2 _ (k2 i) _ (inv_mem (k2 j)), form_apply_inv h1 (k2 j)]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (mul_ne_zero M0 this.1) : ((M * W.index : ℕ) : ℂ_[p]) ≠ 0) (by linear_combination y1 i - y1 j + zC p q' * (M * W.index : ℕ) * y0)
theorem imageRootWeightZeroSubgroup_equivariant : PreservesSubgroupFamily (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) s ∧ PreservesSubgroupFamily (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) (τ (ofAdd 1)) ∧ ∀ k ∈ In Y, PreservesSubgroupFamily (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) k := by
  refine ⟨Ks_Xb_of_lg_comp fr ro tp hs ht nq (q' := q) hs.1 (by simpa only [pow_one] using exists_pow_conj_line_eq_inner_mul_scaled tp hs.1 1) fun W c l h z => ⟨(fr_w2 tp hs ht nq c.1 (Ke_of_Cr c hs.1) h z).2, log_comp_eq_of_commute (.refl s) l⟩,
    Ks_Xb_of_lg_comp fr ro tp hs ht nq (q' := 1) ht.1 (fun z => ⟨1, by simp [← map_inv, ← map_mul]⟩) fun W c l h z => ⟨by rw [log_comp_eq_of_commute (.refl _), z]; rfl, ?_⟩, fun _ ⟨g, e⟩ => e ▸ Ks_Xb_of_lg_comp fr ro tp hs ht nq (q' := 1) (t1_cc g)
      (fun z => ⟨_, by rw [Units.val_one, one_mul, ← map_inv, mul_assoc, mul_conj_eq_conj_mul, ← mul_assoc, ← map_mul]⟩) fun W c l h z => ⟨by rw [log_comp_conj ht c.1 h, z]; rfl, log_comp_conj hs c.1 h g⟩⟩
  obtain ⟨j, f⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero ht c 2
  have p0 := fun n => pow_ne_zero n hp.out.ne_zero
  obtain ⟨a, ke, d, m, e⟩ := exists_high_pow_conj_line_eq_inner_mul_scaled (twisted_pair_pow tp hs.1 (p0 j)) (small_automorphism_pow hs _) (norm_unit_pow_sub_one_lt_one nq _) c.1 1
  obtain ⟨w, hw⟩ := ((pow_dvd_pow _ j.le_succ).trans (dvd_sub_pow_of_dvd_sub ((PadicInt.norm_lt_one_iff_dvd _).1 nq) j)).trans (sub_dvd_pow_sub_pow _ _ (p ^ a))
  rw [mul_one, Units.val_pow_eq_pow_val, eq_add_of_sub_eq hw, one_pow, one_pow, ofAdd_add, map_mul, mul_inv_eq_iff_eq_mul, ← pow_mul] at e
  rw [← pow_mul] at ke
  have n0 := mul_ne_zero (p0 j) (p0 a)
  generalize p ^ j * p ^ a = n at *
  have g : ∀ (i : ℕ) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom W l → lg (τ (ofAdd 1)) l = 0 → ∀ y, l (τ (ofAdd 1) (((s ^ n) ^ i) y)) = l (((s ^ n) ^ i) (τ (ofAdd 1) y)) := Nat.rec (fun _ _ _ _ => rfl) fun i o l h z y => by
    have := fr_w2 (twisted_pair_pow tp hs.1 n0) (small_automorphism_pow hs n) ht (norm_unit_pow_sub_one_lt_one nq n) c.1 ke h z
    rw [pow_succ']
    refine Eq.trans (Eq.symm ((congrArg l (DFunLike.congr_fun e _)).trans ((congrFun (form_comp_conj h m) _).trans ?_))) (o _ this.1 this.2 y)
    refine PadicInt.denseRange_natCast.induction_on (p := fun w => ∀ y, l (τ (ofAdd ((p : ℤ_[p]) ^ j * w)) y) = l y) w ?_ (Nat.rec (by simp) fun b o y => ?_) _
    · rw [Set.setOf_forall]
      exact isClosed_iInter fun y => isClosed_eq (h.1.comp (tp.1.comp ((continuous_const_mul (M := ℤ_[p]) _).prodMk continuous_const))) continuous_const
    rw [Nat.cast_succ, mul_add, ofAdd_add, map_mul, MulAut.mul_apply, o, ← Nat.cast_pow, ← nsmul_eq_mul, ofAdd_nsmul, map_pow]
    exact congrFun ((f l (VirtuallySolubleAction.matrixLog_ho h)).2.2 z) y
  refine smul_right_injective _ (Nat.cast_ne_zero.2 n0 : (n : ℂ_[p]) ≠ 0) ((log_pow_eq_nsmul_log hs c.1 (isForm_comp_of_isOpenInvariant h ht.1 (Ke_of_Cr c ht.1)) n).symm.trans (Eq.trans (funext fun y => ?_) (congrArg (· ∘ τ (ofAdd 1)) (log_pow_eq_nsmul_log hs c.1 h n))))
  simp only [lg, Function.comp_apply, g _ l h z]
end ProPGrothendieck.SO.A.B
