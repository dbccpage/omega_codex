import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FixedFormsEigenvalues

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {V W N : Subgroup Y.Q} {k s t u : MulAut Y.Q} {l : Y.Q → ℤ_[p]}
def fixedFormsNonzeroWeight (V : Subgroup Y.Q) (s t : MulAut Y.Q) : Set (Y.Q → ℤ_[p]) := {l | l ∈ PowerFixedForms p t V ∧ ∃ n ≠ 0, ∃ P : ℤ_[p][X], aeval (pz (s ^ (n : ℕ))) P l = 0 ∧ NoRootOfUnityRoot P}
theorem mem_tower_step_iff {y} : y ∈ nx p s t V ↔ y ∈ V ∧ ∀ l ∈ fixedFormsNonzeroWeight V s t, (p : ℤ_[p]) ∣ l y :=
  dvd_form_of_annihilated_no_root_of_unity.trans (and_congr_right' ⟨fun h l ⟨a, n, b, P, c, d⟩ => h l a n b P c d, fun h l a n b P c d => h l ⟨a, n, b, P, c, d⟩⟩)
theorem t1_co {a b n : ℕ} (b0 : b ≠ 0) {P : ℤ_[p][X]} (r : NoRootOfUnityRoot P) (h : aeval (pz (s ^ a)) P l = 0) (h' : ((1 - pz (s ^ b)) ^ n) l = 0) : l = 0 := by
  have c : IsCoprime (expand ℂ_[p] a (P.map (zC p))) (expand ℂ_[p] b (((1 - X) ^ n : ℤ_[p][X]).map (zC p))) := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ_[p] ℂ_[p] _ _).2 fun z => by
    rw [coe_aeval_eq_eval, expand_eval, expand_eval]
    refine or_iff_not_imp_right.2 fun o => eval_map (zC p) (z ^ a) ▸ r _ (IsOfFinOrder.pow (isOfFinOrder_iff_pow_eq_one.2 ⟨b, b0.bot_lt, ?_⟩))
    simp only [not_not, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X, eval_pow, eval_sub, eval_one, eval_X] at o
    exact (sub_eq_zero.1 (eq_zero_of_pow_eq_zero o)).symm
  obtain ⟨A, B, e⟩ := c
  have z : zC p ∘ (0 : Y.Q → ℤ_[p]) = 0 := _root_.funext fun _ => map_zero _
  have := congrArg (fun P => aeval (pb s) P (zC p ∘ l)) e
  simp only [map_add, map_mul, expand_aeval, pb_pow₂, LinearMap.add_apply, Module.End.mul_apply, ← zC_comp_aeval_pz, h, map_pow, map_sub, map_one, aeval_X, h', z, map_zero, add_zero, Module.End.one_apply] at this
  exact _root_.funext fun y => zC_injective ((congrFun this y).symm.trans (map_zero _).symm)
theorem t1_R (cs : Continuous s) {b : ℕ} (b0 : b ≠ 0) (e : IsOpenInvariant (s ^ b) V) : ∃ M ≠ 0, ∃ (n : ℕ) (R : ℤ_[p][X]), NoRootOfUnityRoot R ∧ (∀ f, IsZeroExtendedHom V f → aeval (pz (s ^ (b * M))) R (((1 - pz (s ^ (b * M))) ^ n) f) = 0) ∧
    ∀ l ∈ fixedFormsNonzeroWeight V s t, aeval (pz (s ^ (b * M))) R l = 0 := by
  obtain ⟨M, M0, n, R, r, h⟩ := exists_poly_annihilates_unipotent_complement (continuous_coe_pow cs b) e
  rw [← pow_mul] at h
  refine ⟨M, M0, n, R, r, h, fun l ⟨a, m, _, P, c, d⟩ => t1_co (s := s) (a := m) (n := n) (mul_ne_zero b0 M0) d ?_ ?_⟩
  · rw [← Module.End.mul_apply, ← (commute_aeval_right (commute_aeval_right (commute_pz (Commute.pow_pow_self s m (b * M))) R).symm P).eq, Module.End.mul_apply, c, map_zero]
  · rw [← Module.End.mul_apply, ((commute_aeval_right ((Commute.one_left _).sub_left (.refl _)) R).pow_left n).eq, Module.End.mul_apply, h l a.1]
theorem exists_fixedFormsNonzeroWeight_restrict_div (cs : Continuous s) (ct : Continuous t) (m : l ∈ fixedFormsNonzeroWeight V s t) (o : IsOpen (W : Set Y.Q)) (le : W ≤ V) {a : ℤ_[p]} (a0 : a ≠ 0) (d : ∀ y ∈ W, a ∣ l y) : ∃ g ∈ fixedFormsNonzeroWeight W s t, ∀ y ∈ W, l y = a * g y := by
  obtain ⟨b, b0, kb⟩ := exists_Ke_pow_of_le cs o
  obtain ⟨c, c0, kc⟩ := exists_Ke_pow_of_le ct o
  obtain ⟨M, M0, -, R, r, -, h⟩ := t1_R (t := t) cs b0 (kb V le)
  obtain ⟨n, n0, f⟩ := m.1.2
  obtain ⟨g, g1, g2⟩ := exists_isFixedAnnihilatedForm_div (u := t ^ (n * c)) ⟨m.1.1, pow_mul t n c ▸ comp_pow_eq_of_comp_eq f c, h l m⟩ le (pow_mul' t n c ▸ (kc W le_rfl).pow n) (pow_mul s b M ▸ (kb W le_rfl).pow M) a0 d
  exact ⟨g, ⟨⟨g1.1, _, mul_ne_zero n0 c0, g1.2.1⟩, _, mul_ne_zero b0 M0, R, g1.2.2, r⟩, g2⟩
theorem inv_mul_pow_apply_mem_of_normal [N.Normal] (h : ∀ y, y⁻¹ * u y ∈ N) (j : ℕ) (y) : y⁻¹ * (u ^ j) y ∈ N :=
  QuotientGroup.eq.1 (congrFun (comp_pow_eq_of_comp_eq (l := QuotientGroup.mk) (_root_.funext fun y => (QuotientGroup.eq.2 (h y)).symm) j) y).symm
theorem t1_cm [n : N.Normal] (le : N ≤ V) (h : ∀ y, y⁻¹ * u y ∈ N) {c : MulAut Y.Q} (cm : Commute c u) (x : Y.Q) (f : IsZeroExtendedHom V l) (y : Y.Q) : l (c (conj x (u y))) = l (u (c (conj x y))) := by
  have := congrFun (form_comp_conj f (le (n.conj_mem _ (inv_mem (h (c x))) (c x)))) (u (c (conj x y)))
  refine .trans (congrArg l ?_) this
  have e : ∀ z, c (u z) = u (c z) := DFunLike.congr_fun cm.eq
  simp [e, mul_assoc]
theorem t1_cl (cs : Continuous s) (ct : Continuous t) (cm : Commute s t) (m : k ∈ Subgroup.closure {s, t}) : Continuous k ∧ Commute k s ∧ Commute k t := by
  induction m using Subgroup.closure_induction with
  | mem x a => exact a.elim (fun e => by rw [e]; exact ⟨cs, .refl _, cm⟩) fun e : x = t => by rw [e]; exact ⟨ct, cm.symm, .refl _⟩
  | one => exact ⟨continuous_id, .one_left _, .one_left _⟩
  | mul x y _ _ a b => exact ⟨show Continuous (x ∘ y) from a.1.comp b.1, a.2.1.mul_left b.2.1, a.2.2.mul_left b.2.2⟩
  | inv _ _ a => exact ⟨continuous_inv_mulAut_of_t2 a.1, a.2.1.inv_left, a.2.2.inv_left⟩
theorem exists_commuting_mul_conj_of_mem_closure_sup (cs : Continuous s) (ct : Continuous t) (cm : Commute s t) (m : k ∈ Subgroup.closure {s, t} ⊔ In Y) : ∃ (c : MulAut Y.Q) (x : Y.Q), (∀ y, k y = c (conj x y)) ∧ Continuous k ∧ Commute c s ∧ Commute c t := by
  have : (In Y).Normal := ⟨by rintro _ ⟨x, rfl⟩ g; exact ⟨g x, MulEquiv.ext fun y => by simp⟩⟩
  obtain ⟨c, m', _, ⟨x, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
  exact ⟨c, x, fun _ => rfl, show Continuous (c ∘ conj x) from (t1_cl cs ct cm m').1.comp (hasMultiplier_conj_one x).1, (t1_cl cs ct cm m').2⟩
theorem t1_k (cs : Continuous s) (ct : Continuous t) (cm : Commute s t) (m : k ∈ Subgroup.closure {s, t} ⊔ In Y) (e : IsOpenInvariant k V) (h : l ∈ fixedFormsNonzeroWeight V s t) : l ∘ k ∈ fixedFormsNonzeroWeight V s t := by
  obtain ⟨c, x, hk, ck, c1, c2⟩ := exists_commuting_mul_conj_of_mem_closure_sup cs ct cm m
  obtain ⟨N, cr, le⟩ := exists_Cr_subset_of_isOpen Y e.1 V.one_mem
  have := normal_of_Cr cr
  obtain ⟨a, a0, fa, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr cs)
  obtain ⟨b, b0, fb, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr ct)
  obtain ⟨M, M0, -, R, r, -, w⟩ := t1_R (t := t) (V := V) cs a0 ⟨e.1, fun y => by rw [← mul_inv_cancel_left y ((s ^ a) y), V.mul_mem_cancel_right (le (fa y))]⟩
  obtain ⟨n, n0, f⟩ := h.1.2
  have a1 := inv_mul_pow_apply_mem_of_normal fa M
  have a2 := inv_mul_pow_apply_mem_of_normal fb n
  have a3 := comp_pow_eq_of_comp_eq f b
  rw [← pow_mul] at a1 a2
  rw [← pow_mul'] at a3
  refine ⟨⟨isForm_comp_of_isOpenInvariant h.1.1 ck e, b * n, mul_ne_zero b0 n0, _root_.funext fun y => ?_⟩, a * M, mul_ne_zero a0 M0, R, _root_.funext fun y => ?_, r⟩
  · simp only [Function.comp, hk]
    exact (t1_cm le a2 (c2.pow_right _) x h.1.1 y).trans (congrFun a3 (c (conj x y)))
  · have := congrFun (w l h) (c (conj x y))
    rw [aeval_pullback_apply_eq_sum] at this ⊢
    simp only [Function.comp, hk, fun j => t1_cm le (inv_mul_pow_apply_mem_of_normal a1 j) ((c1.pow_right _).pow_right _) x h.1.1 y]
    exact this
theorem t1_op (o : IsOpen (V : Set Y.Q)) : IsOpen (nx p s t V : Set Y.Q) := by
  obtain ⟨h, x, L, -, b⟩ := exists_surface_generators_dual_basis Y o
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((o.inter (isOpen_iInter_of_finite fun i => isOpen_lt (b.1 i).1.1.norm (continuous_const (y := (1 : ℝ))))).mem_nhds
    ⟨V.one_mem, Set.mem_iInter.2 fun i => ?_⟩) fun y m => mem_tower_step_iff.2 ⟨m.1, fun l f => ?_⟩)
  · have := Ho_apply_pow (b.1 i).1 V.one_mem 0
    simp_all
  · rw [b.z f.1.1 y]
    exact Finset.dvd_sum fun i _ => (PadicInt.norm_lt_one_iff_dvd _).1 (Set.mem_iInter.1 m.2 i) |>.mul_right _
omit hp in
theorem chain_mono_of_le {G : Type} [Group G] {Z Z' A B : Subgroup G} (le : Z' ≤ Z) (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IndexPCharacterChain p Z A B) : AbsoluteGrothendieck.SurfaceGroupFreeCover.IndexPCharacterChain p Z' A B := by
  induction h with
  | refl a => exact .refl (le.trans a)
  | step B B' f _ a b c d ih => exact .step B B' f ih a (fun y m => b y (le m)) c d
theorem chain_tower_step (cs : Continuous s) (ct : Continuous t) (o : IsOpen (V : Set Y.Q)) {A} (W : Subgroup Y.Q) (l1 : nx p s t V ≤ W) (l2 : W ≤ V) (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IndexPCharacterChain p (nx p s t (nx p s t V)) A W) :
    AbsoluteGrothendieck.SurfaceGroupFreeCover.IndexPCharacterChain p (nx p s t (nx p s t V)) A (nx p s t V) := by
  have oN := t1_op (s := s) (t := t) o
  have := (nx p s t V).quotient_finite_of_isOpen oN
  have := (nx p s t V).finiteIndex_of_finite_quotient
  induction r : (nx p s t V).relIndex W using Nat.strong_induction_on generalizing W with | _ r ih
  by_cases e : W ≤ nx p s t V
  · exact l1.antisymm e ▸ h
  obtain ⟨y, m, n⟩ := SetLike.not_le_iff_exists.1 e
  obtain ⟨l, f, d⟩ : ∃ l ∈ fixedFormsNonzeroWeight V s t, ¬ (p : ℤ_[p]) ∣ l y := by simpa [mem_tower_step_iff, l2 m] using n
  let φ : W →* Multiplicative ℤ_[p] := .mk' (fun y => .ofAdd (l y)) fun a b => f.1.1.2.2 _ (l2 a.2) _ (l2 b.2)
  let lam : W →* Multiplicative (ZMod (p ^ 2)) := (PadicInt.toZModPow 2).toAddMonoidHom.toMultiplicative.comp φ
  let W' := (((Ideal.span {(p : ℤ_[p])}).toAddSubgroup.toSubgroup.comap φ).map W.subtype)
  have w : ∀ z : W, z.1 ∈ W' ↔ (p : ℤ_[p]) ∣ l z := fun z => (Subgroup.mem_map_iff_mem W.subtype_injective).trans Ideal.mem_span_singleton
  have le : W' ≤ W := Subgroup.map_subtype_le _
  have l3 : nx p s t V ≤ W' := fun z a => (w ⟨z, l1 a⟩).2 ((mem_tower_step_iff.1 a).2 l f)
  have k2 : ∀ a : ℤ_[p], PadicInt.toZModPow 2 a = 0 ↔ (p : ℤ_[p]) ^ 2 ∣ a := fun a => by rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  refine ih _ ?_ W' l3 (le.trans l2) (.step W W' lam h (fun a => ?_) (fun z a => ?_) le fun z => (w z).trans ⟨fun a => map_natCast (PadicInt.toZModPow 2 : ℤ_[p] →+* _) p ▸ map_dvd (PadicInt.toZModPow 2) a, fun ⟨c, a⟩ => ?_⟩) rfl
  · rw [← r, ← Subgroup.relIndex_mul_relIndex _ _ _ l3 le]
    have i : (nx p s t V).relIndex W ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ l3 le, mul_ne_zero_iff] at i
    exact lt_mul_of_one_lt_right i.1.bot_lt (lt_of_le_of_ne i.2.bot_lt fun q => d ((w ⟨y, m⟩).1 (Subgroup.relIndex_eq_one.1 q.symm m)))
  · have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
    obtain ⟨v, hv⟩ := ((PadicInt.isUnit_iff.2 ((PadicInt.norm_le_one _).antisymm (not_lt.1 (mt (PadicInt.norm_lt_one_iff_dvd _).1 d)))).map (PadicInt.toZModPow 2)).exists_left_inv
    refine ⟨⟨y, m⟩ ^ (a.toAdd * v).val, ?_⟩
    rw [map_pow]
    show Multiplicative.ofAdd ((a.toAdd * v).val • PadicInt.toZModPow 2 (l y)) = a
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, hv, mul_one]
    rfl
  · obtain ⟨g, g1, g2⟩ := exists_fixedFormsNonzeroWeight_restrict_div cs ct f oN (fun _ b => (mem_tower_step_iff.1 b).1) (Nat.cast_ne_zero.2 hp.1.ne_zero) fun z b => (mem_tower_step_iff.1 b).2 l f
    exact (k2 (l z)).2 (by rw [g2 _ (mem_tower_step_iff.1 a).1, sq]; exact mul_dvd_mul_left _ ((mem_tower_step_iff.1 a).2 g g1))
  · have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
    have := (k2 (l z - p * c.val)).1 (by rw [map_sub, map_mul, map_natCast, map_natCast, ZMod.natCast_zmod_val]; exact sub_eq_zero.2 a)
    simpa using ((dvd_pow_self _ two_ne_zero).trans this).add (dvd_mul_right (p : ℤ_[p]) c.val)
theorem padicInt_dvd_of_norm_le₄ {a b : ℤ_[p]} (a0 : a ≠ 0) (h : ‖b‖ ≤ ‖a‖) : a ∣ b :=
  ⟨⟨b.1 / a.1, by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩, Subtype.ext (mul_div_cancel₀ b.1 (PadicInt.coe_ne_zero.2 a0)).symm⟩
theorem t1_P (cu : Continuous u) (ku : IsOpenInvariant u V) (h : ∃ S : ℂ_[p][X], S.Separable ∧ EqOnHomology V (aeval (pb u) S) 0) :
    ∃ P : ℤ_[p][X], P.eval 1 ≠ 0 ∧ ∀ f, IsZeroExtendedHom V f → aeval (pz u) P f ∘ u = aeval (pz u) P f := by
  classical
  obtain ⟨S, S1, S2⟩ := h
  obtain ⟨h, x, L, -, B⟩ := exists_surface_generators_dual_basis Y ku.1
  obtain ⟨P, e, p1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (mx L (Subtype.val ∘ x) u).charpoly_monic.ne_zero 1
  rw [dvd_iff_isRoot] at p1
  generalize rootMultiplicity 1 (mx L (Subtype.val ∘ x) u).charpoly = i at e
  have F := (Eo_aeval_pb_iff_aeval_matrix B cu ku _).2 (t2_lin (d := 1) (F := ((X - C 1) * P).map (zC p)) (c := i + 1) (fun _ => (one_mul _).symm) S1 ((Eo_aeval_pb_iff_aeval_matrix B cu ku _).1 S2) (by
    rw [RingHom.mapMatrix_apply, Matrix.charpoly_map, e, ← Polynomial.map_pow, mul_pow]
    exact Polynomial.map_dvd _ (mul_dvd_mul (pow_dvd_pow _ i.le_succ) (dvd_pow_self _ i.succ_ne_zero))) (by simp))
  refine ⟨P, p1, fun g hg => _root_.funext fun v => ?_⟩
  have := congrFun ((zC_comp_aeval_pz _).trans (F _ (isForm_padicComplex_comp hg))) v
  rw [map_mul, map_sub, aeval_X, aeval_C, map_one] at this
  exact sub_eq_zero.1 (zC_injective (this.trans (map_zero _).symm))
theorem t1_of (pa : IntersectionNumbers) (s1 : S1) (_ : CommutingPairUniform) (nm : FixedRankIndexFormula) : T1 := by
  intro p hp Y s t q hs hq ht cm ps pt V o
  classical
  refine ⟨t1_op o, lt_of_le_of_ne (fun _ b => (mem_tower_step_iff.1 b).1) fun e => ?_, fun W le oW y m => mem_tower_step_iff.2 ⟨le (mem_tower_step_iff.1 m).1, fun l f => ?_⟩, fun k m e => ⟨t1_op o, fun y => ⟨fun a => ?_, fun a => ?_⟩⟩,
    fun A B h e => e ▸ chain_tower_step hs.1 ht.1 o V (fun _ b => (mem_tower_step_iff.1 b).1) le_rfl (chain_mono_of_le (fun _ b => (mem_tower_step_iff.1 b).1) h)⟩
  rotate_left
  · obtain ⟨g, g1, g2⟩ := exists_fixedFormsNonzeroWeight_restrict_div hs.1 ht.1 f oW le one_ne_zero fun _ _ => one_dvd _
    rw [g2 y (mem_tower_step_iff.1 m).1, one_mul]
    exact (mem_tower_step_iff.1 m).2 g g1
  · exact mem_tower_step_iff.2 ⟨(e.2 y).1 (mem_tower_step_iff.1 a).1, fun l f => by simpa using (mem_tower_step_iff.1 a).2 _ (t1_k hs.1 ht.1 cm (inv_mem m) e.inv f)⟩
  · exact mem_tower_step_iff.2 ⟨(e.2 y).2 (mem_tower_step_iff.1 a).1, fun l f => (mem_tower_step_iff.1 a).2 _ (t1_k hs.1 ht.1 cm m e f)⟩
  have z : ∀ l ∈ fixedFormsNonzeroWeight V s t, l = 0 := fun l f => by_contra fun n => by
    obtain ⟨y, -, w⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.1.1.1.norm.continuousOn
    have a0 : l y ≠ 0 := fun a => n (_root_.funext fun v => norm_le_zero_iff.1 ((w trivial : ‖l v‖ ≤ ‖l y‖).trans_eq (norm_eq_zero.2 a)))
    have m : y ∈ V := by_contra fun b => a0 (f.1.1.2.1 y b)
    obtain ⟨g, g1, g2⟩ := exists_fixedFormsNonzeroWeight_restrict_div hs.1 ht.1 f o le_rfl a0 fun v _ => padicInt_dvd_of_norm_le₄ a0 (w trivial)
    have := (mem_tower_step_iff.1 (e.ge m)).2 g g1
    rw [show g y = 1 from mul_left_cancel₀ a0 ((g2 y m).symm.trans (mul_one _).symm)] at this
    exact PadicInt.prime_p.not_dvd_one this
  obtain ⟨m, r⟩ := nm p Y s t q hs hq ht cm ps pt
  obtain ⟨l, f, n⟩ : ∃ l ∈ PowerFixedForms p t V, l ≠ 0 := by
    by_contra! w
    have := r V o
    rw [fx, Submodule.span_eq_bot.2 w, finrank_bot] at this
    omega
  obtain ⟨I, pa⟩ := pa p Y
  obtain ⟨j1, j2, j3, -⟩ := pa V o
  obtain ⟨y, m, rfl⟩ := (j1 l).1 f.1
  obtain ⟨a, a0, fa⟩ := f.2
  obtain ⟨b, b0, kb⟩ := exists_Ke_pow_of_le hs.1 o
  obtain ⟨c, c0, kc⟩ := exists_Ke_pow_of_le ht.1 o
  obtain ⟨M, M0, d, R, nr, hR, -⟩ := t1_R (t := t) hs.1 b0 (kb V le_rfl)
  have ku : IsOpenInvariant (t ^ (a * c)) V := pow_mul' t a c ▸ (kc V le_rfl).pow a
  have ks : IsOpenInvariant (s ^ (b * M)) V := pow_mul s b M ▸ (kb V le_rfl).pow M
  have cu := continuous_coe_pow ht.1 (a * c)
  obtain ⟨P, p1, hP⟩ := t1_P cu ku (exists_separable_annihilator_pb_pow ht.1 (s1 p Y s t q hs hq ht cm ps pt) (mul_ne_zero a0 c0) ku)
  have j4 := j3 _ _ (hasMultiplier_pow ht (a * c)) ku
  simp only [one_pow, Units.val_one, one_mul] at j4
  have := isFixedAnnihilatedForm_dual_of_one_weight j1 j2 cu (continuous_coe_pow hs.1 _) ku ks (cm.symm.pow_pow _ _) j4 (j3 _ _ (hasMultiplier_pow hs (b * M)) ks) p1 hP hR m (by rw [pow_mul]; exact comp_pow_eq_of_comp_eq fa c)
    fun g hg => congrFun (z g ⟨⟨hg.1, _, mul_ne_zero a0 c0, hg.2.1⟩, _, mul_ne_zero b0 M0, R, hg.2.2, nr⟩) y
  exact n (z _ ⟨⟨f.1, a, a0, fa⟩, _, mul_ne_zero b0 M0, _, this.2.2, towerWeights_nr (fun o => hq (o.of_pow (mul_ne_zero b0 M0))) d⟩)
end ProPGrothendieck.SO.C
