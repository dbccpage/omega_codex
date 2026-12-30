import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PlaceValues

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {k s : MulAut Y.Q}
theorem multiplier_Hm_mul {u v} (a : HasMultiplier₂ k u) (b : HasMultiplier₂ s v) : HasMultiplier₂ (k * s) (u * v) := ⟨a.1.comp b.1, fun l m c d =>
  (b.2 (l.comp k.toMonoidHom) (m.comp k.toMonoidHom) (c.comp a.1) (d.comp a.1)).trans ((congrArg _ (a.2 l m c d)).trans (by simp [mul_assoc, mul_left_comm]))⟩
theorem hasMultiplier_conj_one (y : Y.Q) : HasMultiplier₂ (conj y) 1 := ⟨show Continuous fun z => y * z * y⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
theorem hasMultiplier_pow {u} (a : HasMultiplier₂ k u) (n : ℕ) : HasMultiplier₂ (k ^ n) (u ^ n) := n.rec (by simpa using hasMultiplier_conj_one (1 : Y.Q)) fun n q => by rw [pow_succ, pow_succ]; exact multiplier_Hm_mul q a
theorem exists_monoidHom_eq_form {A : Type} [AddCommGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom U l) : ∃ f : U →* Multiplicative A, ∀ y : U, l y = (f y).toAdd := ⟨.mk' (fun y => .ofAdd (l y)) fun a b => h.2.2 _ a.2 _ b.2, fun _ => rfl⟩
theorem form_comp_conj {A : Type} [AddCommGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom U l) {y} (m : y ∈ U) : l ∘ conj y = l := _root_.funext fun z => (em (z ∈ U)).elim
  (fun o => (exists_monoidHom_eq_form h).elim fun f e => (e ((⟨y, m⟩ : U) * (⟨z, o⟩ : U) * (⟨y, m⟩ : U)⁻¹)).trans (by rw [map_mul f, map_mul f, map_inv f, mul_inv_cancel_comm]; exact (e ⟨z, o⟩).symm)) fun o => (h.2.1 _ (mt (U.le_normalizer m z).2 o)).trans (h.2.1 z o).symm
theorem Pp_conj_mul (y : Y.Q) (a : IsFrattiniTrivial p k) : IsFrattiniTrivial p (conj y * k) := ⟨(hasMultiplier_conj_one y).1.comp a.1, fun f o => (congrArg (· ∘ k) (form_comp_conj o trivial)).trans (a.2 f o)⟩
theorem finite_forms_zmod : Finite {f : Y.Q → ZMod p // IsZeroExtendedHom ⊤ f} := .of_injective (fun f => f.1 ∘ Sum.elim Y.a Y.b) fun f g e => Subtype.ext (_root_.funext (SurfaceGroupOuterActions.M.mk_dense (proP_surfaceGroup Y) Y.sf
  ((MonoidHom.mk' (fun y => Multiplicative.ofAdd (f.1 y)) fun a b => f.2.2.2 a trivial b trivial).eqLocus (.mk' (fun y => .ofAdd (g.1 y)) fun a b => g.2.2.2 a trivial b trivial)) (isClosed_eq (f := f.1) (g := g.1) f.2.1 g.2.1) (congrFun e)))
theorem tr_conj_mul (c : Continuous k) (e : IsOpenInvariant k U) {y} (m : y ∈ U) : tr p (conj y * k) U = tr p k U := by
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y e.1
  rw [b.tr (k := conj y * k) ((hasMultiplier_conj_one y).1.comp c) ((IsNormalIn.ke ⟨le_rfl, U.le_normalizer⟩ e.1 m).mul e), b.tr c e]
  exact congrArg (fun A : Matrix _ _ _ => zC p A.trace) (Matrix.ext fun i j => congrFun (form_comp_conj (b.1 i).1 m) _)
theorem exists_lefschetz_ne_zero_near_one (o : IsOpen (U : Set Y.Q)) : ∃ N ≤ U, IsOpenCharacteristicSubgroup N ∧ ∀ k : MulAut Y.Q, Continuous k → (∀ y, y⁻¹ * k y ∈ N) → IsFrattiniTrivial p k ∧ IsOpenInvariant k U ∧ 2 - tr p k U ≠ 0 := by
  obtain ⟨h, x, l, sf, b⟩ := exists_surface_generators_dual_basis Y o
  have := finite_forms_zmod (Y := Y)
  have z : ∀ {A : Type} [AddCommGroup A] [TopologicalSpace A] {V} {f : Y.Q → A}, IsZeroExtendedHom V f → f 1 = 0 := fun h => (exists_monoidHom_eq_form h).elim fun f e => (e 1).trans (by simp)
  have n0 : (0 : ℝ) < ‖(2 - (h + h : ℕ) : ℤ_[p])‖ := norm_pos_iff.2 (sub_ne_zero.2 (by have := sf.1; exact_mod_cast (by omega)))
  obtain ⟨N, cr, hN⟩ := exists_Cr_subset_of_isOpen Y ((o.inter (isOpen_iInter_of_finite fun f : {f : Y.Q → ZMod p // IsZeroExtendedHom ⊤ f} => (isOpen_discrete {0}).preimage f.2.1)).inter (isOpen_iInter_of_finite fun i => isOpen_lt (b.1 i).1.1.norm continuous_const))
    ⟨⟨U.one_mem, Set.mem_iInter.2 fun f => z f.2⟩, Set.mem_iInter.2 fun i => (norm_eq_zero.2 (z (b.1 i).1)).trans_lt (half_pos n0)⟩
  refine ⟨N, fun y m => (hN m).1.1, cr, fun k c t => ?_⟩
  have a : ∀ {A : Type} [AddCommGroup A] [TopologicalSpace A] {V} {f : Y.Q → A}, IsZeroExtendedHom V f → U ≤ V → ∀ y ∈ V, f (k y) = f y + f (y⁻¹ * k y) := fun h e y m => by rw [← h.2.2 y m _ (e (hN (t y)).1.1), mul_inv_cancel_left]
  have e : IsOpenInvariant k U := ⟨o, fun y => by rw [← mul_inv_cancel_left y (k y), U.mul_mem_cancel_right (hN (t y)).1.1]⟩
  refine ⟨⟨c, fun f u => _root_.funext fun y => (a u le_top y trivial).trans (add_eq_left.2 (Set.mem_iInter.1 (hN (t y)).1.2 ⟨f, u⟩))⟩, e, fun w => ?_⟩
  rw [b.tr c e, sub_eq_zero, ← map_ofNat (zC p) 2, zC_injective.eq_iff, Matrix.trace, Finset.sum_congr (f := fun i => (mx l (Subtype.val ∘ x) k).diag i) rfl fun i _ => (a (b.1 i).1 le_rfl _ (x i).2).trans (congrArg (· + _) (((b.1 i).2.2 i).trans (if_pos rfl))), Finset.sum_add_distrib, ← sub_eq_iff_eq_add'] at w
  refine (half_lt_self n0).not_ge (le_of_eq_of_le (congrArg norm (Eq.trans (by simp) w)) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos n0).le fun i _ => le_of_lt (Set.mem_iInter.1 (hN (t _)).2 i)))
theorem pb_pow₂ (n : ℕ) : pb k ^ n = pb (k ^ n) := n.rec rfl fun n q => by rw [pow_succ', pow_succ, q]; rfl
theorem Ho_aeval_pb (c : Continuous k) (e : IsOpenInvariant k U) (f : ℂ_[p][X]) {m} (h : IsZeroExtendedHom U m) : IsZeroExtendedHom U (aeval (pb k) f m) := Ho_of_mem_span (by
  rw [aeval_endomorphism]
  exact sum_mem fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span (by rw [pb_pow₂]; exact isForm_comp_of_isOpenInvariant h (continuous_coe_pow c n) (e.pow n))))
theorem Eo_aeval_pb_iff_aeval_matrix {I : Type} [Fintype I] [DecidableEq I] {l : I → Y.Q → ℤ_[p]} {x} (b : IsDualBasisOfForms U l x) (c : Continuous k) (e : IsOpenInvariant k U) (f : ℂ_[p][X]) : EqOnHomology U (aeval (pb k) f) 0 ↔ aeval ((zC p).mapMatrix (mx l x k)) f = 0 := by
  have w : ∀ i j, aeval (pb k) f (zC p ∘ l i) (x j) = aeval ((zC p).mapMatrix (mx l x k)) f i j := fun i j => by
    simp only [aeval_eq_sum_range, pb_pow₂, ← map_pow, ← b.pow c e, LinearMap.sum_apply, Finset.sum_apply, Matrix.sum_apply]; rfl
  refine ⟨fun h => Matrix.ext fun i j => (w i j).symm.trans (congrFun (h _ (isForm_padicComplex_comp (b.1 i).1)) _), fun h m o => ?_⟩
  rw [show m = ∑ i, m (x i) • zC p ∘ l i from _root_.funext fun y => by simp [b.2 m o y, mul_comm], map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, show aeval (pb k) f (zC p ∘ l i) = 0 from _root_.funext fun y => (b.2 _ (Ho_aeval_pb c e f (isForm_padicComplex_comp (b.1 i).1)) y).trans (by simp only [w, h]; simp), smul_zero]
theorem Ho_indicator_and_eq_zero_of_restrict {m : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U m) (o : IsOpen (O : Set Y.Q)) (le : O ≤ U) : IsZeroExtendedHom O (Set.indicator O m) ∧ ((∀ y ∈ O, m y = 0) → m = 0) := by
  refine ⟨⟨h.1.indicator (by simp [IsClopen.frontier_eq ⟨O.isClosed_of_isOpen o, o⟩]) , fun y => (Set.indicator_of_notMem · m), fun y a z b => by
    rw [Set.indicator_of_mem a, Set.indicator_of_mem b, Set.indicator_of_mem (O.mul_mem a b), h.2.2 y (le a) z (le b)]⟩, fun w => _root_.funext fun y => (em (y ∈ U)).elim (fun a => ?_) (h.2.1 y)⟩
  have := O.quotient_finite_of_isOpen o
  obtain ⟨n, n0, -, q⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y
  obtain ⟨f, e⟩ := exists_monoidHom_eq_form h
  have := (e (⟨y, a⟩ ^ n)).symm.trans (w _ q)
  rw [map_pow, toAdd_pow, ← e] at this
  simpa [n0.ne'] using this
theorem exists_separable_annihilator_pb_pow (c : Continuous k) (h : ∀ O, IsOpenCharacteristicSubgroup O → ∃ P : ℂ_[p][X], P.Separable ∧ EqOnHomology O (aeval (pb k) P) 0) {n : ℕ} (n0 : n ≠ 0) (e : IsOpenInvariant (k ^ n) U) : ∃ P : ℂ_[p][X], P.Separable ∧ EqOnHomology U (aeval (pb (k ^ n)) P) 0 := by
  classical
  obtain ⟨O, cr, le⟩ := exists_Cr_subset_of_isOpen Y e.1 U.one_mem
  obtain ⟨P, a, b⟩ := h O cr
  let P' := ∏ z ∈ P.roots.toFinset.image (· ^ n), (X - C z)
  have s : P'.Separable := separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id
  have n1 := (expand_ne_zero n0.bot_lt).2 s.ne_zero
  obtain ⟨g, d⟩ := (IsAlgClosed.splits P).dvd_of_roots_le_roots a.ne_zero ((Multiset.le_iff_subset (nodup_roots a)).2 fun z m => (mem_roots n1).2 (by
    rw [IsRoot, expand_eval, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 m)) (by simp)))
  refine ⟨P', s, fun m o => (Ho_indicator_and_eq_zero_of_restrict (Ho_aeval_pb (continuous_coe_pow c n) e P' o) cr.1 le).2 fun y u => ?_⟩
  have := congrFun (congrArg (aeval (pb k) g) (b _ (Ho_indicator_and_eq_zero_of_restrict o cr.1 le).1)) y
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, ← d, expand_aeval, pb_pow₂, LinearMap.zero_apply, map_zero] at this
  refine Eq.trans ?_ this
  simp only [aeval_eq_sum_range, pb_pow₂, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (Set.indicator_of_mem (cr.2 _ (continuous_coe_pow (continuous_coe_pow c n) j) y u) m).symm
theorem finsum_lefschetz_conj_eq_relIndex_mul (rm : LefschetzNumbersIntegralSum) (h : HasMultiplier₂ k 1) (e : IsOpenInvariant k U) (f : IsOpenInvariant k O) (n : IsNormalIn U O) : ∑ᶠ x : U ⧸ O.subgroupOf U, (2 - tr p (conj x.out.1 * k) O) = O.relIndex U * (2 - tr p k U) := by
  classical
  have := O.quotient_finite_of_isOpen f.1
  have := O.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  have := (Subgroup.normal_subgroupOf_iff_le_normalizer n.1).2 n.2
  obtain ⟨a, ha⟩ := rm p Y k U O h e f.1
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun x _ => ha O le_rfl n f _ x.out.2, ← tr_conj_mul h.1 e U.one_mem, ha U n.1 ⟨le_rfl, U.le_normalizer⟩ e 1 U.one_mem, Finsupp.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ => ?_)
  beta_reduce
  rw [← Finset.mul_sum, mul_left_comm, Nat.card_congr (Equiv.subtypeUnivEquiv fun y => U.mul_mem (U.mul_mem (U.mul_mem (U.inv_mem y.out.2) U.one_mem) ((e.2 _).2 y.out.2)) z.2), show Nat.card _ = 1 from U.relIndex_self, ← Nat.cast_sum, ← Nat.card_sigma, Nat.cast_one, mul_one]
  refine congrArg (fun i : ℕ => _ * (i : ℂ_[p])) (Nat.card_congr ((Equiv.sigmaCongrRight fun x => .subtypeEquivRight fun y => ?_).trans (.sigmaFiberEquiv fun y : U ⧸ O.subgroupOf U => (↑(y.out * z⁻¹ * (⟨k y.out, (e.2 _).2 y.out.2⟩ : U)⁻¹) : U ⧸ O.subgroupOf U))))
  conv_rhs => rw [← x.out_eq', QuotientGroup.eq]
  exact (n.2 (U.mul_mem ((e.2 _).2 y.out.2) z.2) _).trans (by simp [Subgroup.mem_subgroupOf, mul_assoc])
theorem eq_of_conj_eq_conj {y z : Y.Q} (h : conj y = conj z) : y = z := (inv_mul_eq_one.1 ((AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.2 _ fun v => by
  have : y * v * y⁻¹ = z * v * z⁻¹ := DFunLike.congr_fun h v
  rw [mul_assoc z⁻¹, ← inv_mul_cancel_right (y * v) y, this]; group)).symm
theorem comp_pow_eq_of_comp_eq {A : Type} {l : Y.Q → A} (h : l ∘ k = l) (n : ℕ) : l ∘ ⇑(k ^ n) = l := n.rec rfl fun n q => by rw [pow_succ]; exact (congrArg (· ∘ k) q).trans h
theorem mem_powerFixedForms_of_mem_span {l} (h : l ∈ Submodule.span ℤ_[p] (PowerFixedForms p k U)) : l ∈ PowerFixedForms p k U := ⟨Ho_of_mem_span (Submodule.span_mono (fun _ => And.left) h), by
  induction h using Submodule.span_induction with
  | mem _ h => exact h.2
  | zero => exact ⟨1, one_ne_zero, rfl⟩
  | add _ _ _ _ a b => exact a.elim fun n a => b.elim fun m b => ⟨n * m, mul_ne_zero a.1 b.1, congrArg₂ (· + ·) (pow_mul k n m ▸ comp_pow_eq_of_comp_eq a.2 m) (pow_mul' k n m ▸ comp_pow_eq_of_comp_eq b.2 n)⟩
  | smul r _ _ a => exact a.imp fun _ => And.imp_right (congrArg (r • ·))⟩
theorem dvd_form_of_annihilated_no_root_of_unity {y} : y ∈ nx p s k U ↔ y ∈ U ∧ ∀ l ∈ PowerFixedForms p k U, ∀ n ≠ 0, ∀ P : ℤ_[p][X], aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] (s ^ (n : ℕ)) : Module.End _ _) P l = 0 →
    (∀ z : ℂ_[p], IsOfFinOrder z → P.eval₂ (zC p) z ≠ 0) → (p : ℤ_[p]) ∣ l y := ⟨fun m => by
  have u := (Subgroup.closure_le U).2 (fun _ => And.left) m
  refine ⟨u, fun l a n b P c d => (exists_monoidHom_eq_form a.1).elim fun f e => ?_⟩
  obtain ⟨v, w, rfl⟩ := (Subgroup.closure_le (((Ideal.span {(p : ℤ_[p])}).toAddSubgroup.toSubgroup.comap f).map U.subtype)).2 (fun z o => by exact ⟨⟨z, o.1⟩, Ideal.mem_span_singleton.2 ((o.2 l a n b P c d).trans (e ⟨z, o.1⟩).dvd), rfl⟩) m
  exact (e v).symm ▸ Ideal.mem_span_singleton.1 w, fun m => Subgroup.subset_closure m⟩
end ProPGrothendieck.SO.C
