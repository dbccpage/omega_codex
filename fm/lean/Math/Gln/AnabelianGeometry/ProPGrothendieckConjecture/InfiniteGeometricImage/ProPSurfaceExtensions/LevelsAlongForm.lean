import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.FormValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Norm

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V ProPGrothendieck.SO.U ProPGrothendieck.SO.C MulAction Multiplicative Subgroup
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem exists_open_subgroup_extend_character {G H A : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] [Group H] [TopologicalSpace H] [CompactSpace H] [Group A] [TopologicalSpace A] [DiscreteTopology A] (ι : H →* G) (c : Continuous ι) (i : Function.Injective ι)
    (γ : H →* A) (d : Continuous γ) : ∃ (W : Subgroup G) (m : W →* A), IsOpen (W : Set G) ∧ Continuous m ∧ ∀ h, ∃ o, m ⟨ι h, o⟩ = γ h := by
  have := profinite_t2Space (B := G)
  obtain ⟨T, t, e⟩ := (c.isClosedEmbedding i).isInducing.isOpen_iff.1 ((isOpen_discrete {1}).preimage d)
  obtain ⟨O, o, n, l⟩ := exists_open_normal_subset₂ t (by simpa using e.ge (map_one γ))
  have := QuotientGroup.discreteTopology o
  let f := ((QuotientGroup.mk' O).comp ι).rangeRestrict
  obtain ⟨g, q⟩ : ∃ g : _ →* A, ∀ h, g (f h) = γ h := ⟨_, f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (MonoidHom.rangeRestrict_surjective _)) ⟨γ, fun h m => e.le (l ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val m)))⟩⟩
  exact ⟨_, g.comp ((QuotientGroup.mk' O).subgroupComap _), (isOpen_discrete (((QuotientGroup.mk' O).comp ι).range : Set (G ⧸ O))).preimage QuotientGroup.continuous_mk, (continuous_of_discreteTopology (f := g)).comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _), fun h => ⟨⟨h, rfl⟩, q h⟩⟩
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U W O : Subgroup Y.Q} {A : Y.Q → ℤ_[p]} {I}
theorem Ho_apply_conj (h : IsZeroExtendedHom W A) {w x} (a : w ∈ W) (b : x ∈ W) : A (w⁻¹ * x * w) = A x := by
  have := h.2.2 _ a _ (mul_mem (mul_mem (inv_mem a) b) a)
  rw [show w * (w⁻¹ * x * w) = x * w by group, h.2.2 _ b _ a, add_comm] at this
  exact (add_left_cancel this).symm
theorem mul_form_eq_of_pow {B : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom U A) (h' : IsZeroExtendedHom W B) (o : IsOpen (O : Set Y.Q)) {a b : ℤ_[p]} {z} (u : z ∈ U) (w : z ∈ W) (e : ∀ n : ℕ, z ^ n ∈ O → a * A (z ^ n) = b * B (z ^ n)) : a * A z = b * B z := by
  have := O.quotient_finite_of_isOpen o
  obtain ⟨n, n0, -, m⟩ := exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite z
  have := e n m
  rw [u_n h u, u_n h' w, nsmul_eq_mul, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n0.ne') (by linear_combination this)
variable (h : IsZeroExtendedHom U A) (o : IsOpen (U : Set Y.Q))
abbrev formLevelSubgroup (n : ℕ) := formPreimageSubgroup h (.span {(p : ℤ_[p]) ^ n})
theorem mem_formLevelSubgroup_iff {n z} : z ∈ formLevelSubgroup h n ↔ z ∈ U ∧ (p : ℤ_[p]) ^ n ∣ A z := and_congr_right' Ideal.mem_span_singleton
include o
theorem isOpen_formLevelSubgroup (n) : IsOpen (formLevelSubgroup h n : Set Y.Q) := o.inter (by
  rw [← PadicInt.ker_toZModPow]; exact ((isLocallyConstant_toZModPow₇ n).comp_continuous h.1).isOpen_fiber 0)
omit o in
theorem eventually_inf_formLevelSubgroup_le (c : IsClosed (O : Set Y.Q)) (w : IsOpen (W : Set Y.Q)) (l : ∀ z ∈ O, A z = 0 → z ∈ W) : ∀ᶠ n in Filter.atTop, O ⊓ formLevelSubgroup h n ≤ W := by
  obtain ⟨δ, d, e⟩ := (c.sdiff w).isCompact.exists_forall_le' (a := 0) h.1.norm.continuousOn fun z m => norm_pos_iff.2 fun q => m.2 (l z m.1 q)
  obtain ⟨N, n⟩ := PadicInt.exists_pow_neg_lt p d
  exact (Filter.eventually_ge_atTop N).mono fun k q z m => by_contra fun u => ((e z ⟨m.1, u⟩).trans ((PadicInt.norm_le_pow_iff_mem_span_pow _ N).2
    (Ideal.mem_span_singleton.2 ((pow_dvd_pow _ q).trans ((mem_formLevelSubgroup_iff h).1 m.2).2)))).not_gt n
omit o in
theorem exists_pPow_mul_eq_form (pa : IsIntersectionPairingFamily I) (w : IsOpen (W : Set Y.Q)) {n} (l : W ≤ formLevelSubgroup h n) : ∃ z ∈ W, ∀ v ∈ W, p ^ n * I W z v = A v := by
  choose q e using fun v : W => ((mem_formLevelSubgroup_iff h).1 (l v.2)).2
  have i := mul_right_injective₀ (pow_ne_zero n (NeZero.ne (p : ℤ_[p])))
  obtain ⟨x, a, b⟩ := IR.exists_extension_of_continuous_additive₂ w (((continuous_const_mul _).isClosedEmbedding i).isInducing.continuous_iff.2 ((h.1.comp continuous_subtype_val).congr e)) fun u v => i (by
    simp only [mul_add, ← e]; exact h.2.2 _ (l u.2).1 _ (l v.2).1)
  obtain ⟨z, m, rfl⟩ := ((pa W w).1 x).1 a
  exact ⟨z, m, fun v u => (congrArg _ (b ⟨v, u⟩)).trans (e ⟨v, u⟩).symm⟩
omit o h
set_option maxHeartbeats 400000 in
theorem dualOfFormAlongLevels_holds : DualOfFormAlongLevels := by
  intro p hp Y U α o c s
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨I, pa⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨A, h, hA⟩ := IR.exists_extension_of_continuous_additive₂ o (continuous_toAdd.comp c) fun u v => congrArg toAdd (map_mul α u v)
  replace hA : ∀ z : U, A z = (α z).toAdd := hA
  have p0 := fun n => pow_ne_zero n (NeZero.ne (p : ℤ_[p]))
  have ou := isOpen_formLevelSubgroup h o
  have an : ∀ n, formLevelSubgroup h (n + 1) ≤ formLevelSubgroup h n := fun n z m => (mem_formLevelSubgroup_iff h).2 ⟨m.1, (pow_dvd_pow _ n.le_succ).trans ((mem_formLevelSubgroup_iff h).1 m).2⟩
  have ix : ∀ n, (formLevelSubgroup h n).relIndex U = p ^ n := fun n => by
    let φ := (AddMonoidHom.toMultiplicative (PadicInt.toZModPow (p := p) n).toAddMonoidHom).comp α
    rw [relIndex, show (formLevelSubgroup h n).subgroupOf U = φ.ker from Subgroup.ext fun z => (and_iff_right z.2).trans (by rw [← PadicInt.ker_toZModPow, Set.mem_preimage, Subgroup.subtype_apply, hA]; rfl), index_ker,
      φ.range_eq_top.2 ((ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n)).comp (show Function.Surjective fun z => (α z).toAdd from s)), card_top]
    exact Nat.card_zmod _
  have nm : ∀ n, ∀ g ∈ U, ∀ z ∈ formLevelSubgroup h n, g⁻¹ * z * g ∈ formLevelSubgroup h n := fun n g a z b => (mem_formLevelSubgroup_iff h).2 ⟨mul_mem (mul_mem (inv_mem a) b.1) a, Ho_apply_conj h a b.1 ▸ ((mem_formLevelSubgroup_iff h).1 b).2⟩
  have cl : ∀ n, IsClosed {y | y ∈ formLevelSubgroup h n ∧ ∀ v ∈ formLevelSubgroup h n, p ^ n * I (formLevelSubgroup h n) y v = A v} := fun n => (isClosed_of_isOpen _ (ou n)).inter (show IsClosed {y | ∀ v ∈ formLevelSubgroup h n, p ^ n * I (formLevelSubgroup h n) y v = A v} by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun m => isClosed_eq ((continuous_const.mul (u_ho pa (ou n) m).1.neg).congr fun y => congrArg (_ * ·) ((pa _ (ou n)).2.1 y v).symm) continuous_const)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {y | y ∈ formLevelSubgroup h n ∧ ∀ v ∈ formLevelSubgroup h n, p ^ n * I (formLevelSubgroup h n) y v = A v}) (fun n y m => ⟨an n m.1, fun v u => mul_left_cancel₀ (p0 1) (by
    rw [← mul_assoc, ← pow_add, add_comm]
    refine mul_form_eq_of_pow (u_ho pa (ou n) (an n m.1)) h (ou (n + 1)) u u.1 fun k w => ?_
    have := finiteIndex_of_isOpen_subgroup (ou (n + 1))
    have := Fintype.ofFinite (formLevelSubgroup h n ⧸ (formLevelSubgroup h (n + 1)).subgroupOf (formLevelSubgroup h n))
    have i := relIndex_mul_relIndex _ _ _ (an n) (fun _ m => m.1 : formLevelSubgroup h n ≤ U)
    rw [ix, ix, pow_succ'] at i
    rw [((pa _ (ou n)).2.2.2.1 _ (an n) (ou _) y m.1).2.2 _ fun g a => nm _ g a.1 _ w, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, Finset.mul_sum,
      Finset.sum_congr rfl fun q _ => (m.2 _ (nm _ _ q.out.2.1 _ w)).trans (Ho_apply_conj h q.out.2.1 w.1), Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, pow_one]
    exact congrArg (fun a : ℕ => (a : ℤ_[p]) * _) (mul_right_cancel₀ (pow_ne_zero _ hp.out.ne_zero) i))⟩) (fun n => exists_pPow_mul_eq_form h pa (ou n) le_rfl) (cl 0).isCompact cl
  replace hy := Set.mem_iInter.1 hy
  have yU := (hy 0).1.1
  have y0 : A y = 0 := PadicInt.ext_of_toZModPow.1 fun n => (PadicInt.ker_toZModPow n).ge (hy n).1.2 |>.trans (map_zero _).symm
  have ky : ∀ z : α.ker, A z.1 = 0 := fun z => (hA _).trans z.2
  have kn : ∀ n (z : α.ker), z.1.1 ∈ formLevelSubgroup h n := fun n z => (mem_formLevelSubgroup_iff h).2 ⟨z.1.2, ky z ▸ dvd_zero _⟩
  have := profinite_of_isClosed₃ (isClosed_of_isOpen U o)
  have := profinite_of_isClosed₃ (U := α.ker) (isClosed_singleton.preimage c)
  refine ⟨⟨⟨y, yU⟩, (hA _).symm.trans y0⟩, (isPairingDual_iff pa o yU α).2 ⟨1, fun z => ?_⟩, fun k γ y' k1 k2 k3 d e => ?_, fun V _ δ n v d t => ?_⟩
  · have := (hy 0).2
    rw [show formLevelSubgroup h 0 = U from Subgroup.ext fun z => by simp [mem_formLevelSubgroup_iff]] at this
    simpa [← hA] using (this z z.2).symm
  · obtain ⟨W, m, w, cm, q⟩ := exists_open_subgroup_extend_character (U.subtype.comp α.ker.subtype) (continuous_subtype_val.comp continuous_subtype_val) (Subtype.val_injective.comp Subtype.val_injective) γ d
    obtain ⟨n, l⟩ := (eventually_inf_formLevelSubgroup_le h (isClosed_of_isOpen U o) w fun z a b => (q ⟨⟨z, a⟩, (hA _).symm.trans b⟩).1).exists
    replace l := (le_inf (fun _ m => m.1) le_rfl).trans l
    obtain ⟨L, a, b⟩ := exists_padicInt_lift_of_zmod_character₂ (ou n) (m.comp (inclusion l)) (cm.comp (continuous_inclusion l))
    obtain ⟨x, u, rfl⟩ := ((pa _ (ou n)).1 L).1 a
    have ak : ∀ z ∈ U, A (k z) = A z := fun z m => (hA ⟨_, (k2 z).2 m⟩).trans ((congrArg _ (k3 ⟨z, m⟩ _ rfl)).trans (hA _).symm)
    have ke : ∀ z, k z ∈ formLevelSubgroup h n ↔ z ∈ formLevelSubgroup h n := fun z => by rw [mem_formLevelSubgroup_iff, mem_formLevelSubgroup_iff, k2]; exact and_congr_right fun m => by rw [ak z m]
    obtain ⟨x, rfl⟩ := k.surjective x
    refine (q y').2.symm.trans (.trans (toAdd.injective ((b ⟨_, kn n y'⟩).symm.trans (.trans (congrArg _ (mul_left_cancel₀ (p0 n) ?_)) (b ⟨y, (hy n).1⟩)))) (q ⟨⟨y, yU⟩, _⟩).2)
    change _ * I _ _ y'.1.1 = _ * I _ _ y
    rw [e, (pa _ (ou n)).2.2.1 k 1 k1 ⟨ou n, ke⟩, (pa _ (ou n)).2.1 x, (pa _ (ou n)).2.1 (k x), Units.val_one, one_mul, mul_neg, mul_neg, (hy n).2 _ u, (hy n).2 _ ((ke x).1 u), ak x ((ke x).1 u).1]
  have vo : IsOpen ((V.subgroupOf α.ker : Subgroup _) : Set α.ker) := v.preimage continuous_subtype_val
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ vo)
  have v' : IsOpen (V.map U.subtype : Set Y.Q) := o.isOpenMap_subtype_val _ v
  obtain ⟨W, m, w, cm, q⟩ := exists_open_subgroup_extend_character ((U.subtype.comp α.ker.subtype).comp (V.subgroupOf α.ker).subtype) ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_subtype_val) ((Subtype.val_injective.comp Subtype.val_injective).comp Subtype.val_injective) δ d
  obtain ⟨N, l, l'⟩ := ((eventually_inf_formLevelSubgroup_le h (isClosed_of_isOpen _ v') w (by rintro _ ⟨z, a, rfl⟩ b; exact (q ⟨⟨z, (hA _).symm.trans b⟩, a⟩).1)).and (eventually_inf_formLevelSubgroup_le h (isClosed_of_isOpen U o) (W := (α.ker ⊔ V).map U.subtype)
    (isOpen_mono (map_mono le_sup_right) v') fun z a b => ⟨⟨z, a⟩, mem_sup_left ((hA _).symm.trans b), rfl⟩)).exists
  obtain ⟨T, hT⟩ : ∃ T, T = V.map U.subtype ⊓ formLevelSubgroup h N := ⟨_, rfl⟩
  have tO : IsOpen (T : Set Y.Q) := hT ▸ v'.inter (ou N)
  have tl : T ≤ formLevelSubgroup h N := hT ▸ inf_le_right
  have tm : ∀ z : α.ker, z.1.1 ∈ T ↔ z.1 ∈ V := fun z => hT ▸ (and_iff_left (kn N z)).trans (mem_map_iff_mem U.subtype_injective)
  have tn : ∀ g ∈ U, ∀ z ∈ T, g⁻¹ * z * g ∈ T := by subst hT; rintro g a _ ⟨⟨z, b, rfl⟩, e⟩; exact ⟨⟨_, n.conj_mem' z b ⟨g, a⟩, rfl⟩, nm N g a _ e⟩
  rw [← hT] at l
  obtain ⟨L, a, b⟩ := exists_padicInt_lift_of_zmod_character₂ tO (m.comp (inclusion l)) (cm.comp (continuous_inclusion l))
  obtain ⟨x, u, rfl⟩ := ((pa _ tO).1 L).1 a
  obtain ⟨z, z1, z2⟩ := exists_pPow_mul_eq_form h pa tO tl
  obtain ⟨f, e⟩ := exists_monoidHom_eq_form (u_ho pa tO z1)
  refine ⟨T, ⟨z, z1⟩, f, m.comp (inclusion l), tO, hT ▸ inf_le_left, (isPairingDual_iff pa tO z1 f).2 ⟨1, fun v => by simp [e]⟩, cm.comp (continuous_inclusion l), fun r => t ?_,
    fun v => ⟨⟨_, (tm _).2 v.2⟩, rfl, (e _).symm.trans (mul_left_cancel₀ (p0 N) ((z2 _ ((tm _).2 v.2)).trans (by rw [ky]; exact (mul_zero _).symm))), (q v).2⟩⟩
  let μ : V.subgroupOf α.ker →* Multiplicative ℤ_[p] := .mk' (fun v => ofAdd (I T x v.1.1)) fun u v => a.2.2 _ ((tm _).2 u.2) _ ((tm _).2 v.2)
  have cμ : Continuous μ := a.1.comp (by fun_prop)
  have := Fintype.ofFinite (α.ker ⧸ V.subgroupOf α.ker)
  have k1 : ∀ g, (δ.transfer g).toAdd = PadicInt.toZMod (μ.transfer g).toAdd := fun g => by
    rw [tr_sum vo d, tr_sum vo cμ, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    exact Finset.sum_congr rfl fun r _ => ((b ⟨_, (tm _).2 (ka _ g r).2⟩).trans (congrArg _ (q (ka _ g r)).2)).symm
  have k2 : ∀ g : α.ker, g.1 ∈ V → (μ.transfer g).toAdd = I (formLevelSubgroup h N) x g.1 := fun g r => by
    rw [SO.U.transfer_toAdd_eq_finsum μ fun s => n.conj_mem' _ r s.1, ((pa _ (ou N)).2.2.2.1 _ tl tO x u).2.2 _ fun s i => tn s i.1 _ ((tm g).2 r), AbsoluteGrothendieck.SurfaceGroupFreeCover.cor]
    refine finsum_eq_of_bijective (fun s => ((⟨_, kn N s.out⟩ : formLevelSubgroup h N) : _ ⧸ T.subgroupOf _)) ⟨fun s s' i => s.out_eq'.symm.trans (.trans (QuotientGroup.eq.2 ((tm (s.out⁻¹ * s'.out)).1 ((QuotientGroup.eq (s := T.subgroupOf (formLevelSubgroup h N))).1 i))) s'.out_eq'),
      QuotientGroup.mk_surjective.forall.2 fun s => ?_⟩ fun s => ?_
    · obtain ⟨_, i0, j⟩ := l' ⟨s.2.1, s.2⟩
      obtain ⟨k, i, v, i', rfl⟩ := mem_sup_of_normal_right.1 i0
      obtain ⟨v', j'⟩ := QuotientGroup.mk_out_eq_mul (V.subgroupOf α.ker) ⟨k, i⟩
      refine ⟨↑(⟨k, i⟩ : α.ker), QuotientGroup.eq.2 (show _⁻¹ * s.1 ∈ T from hT ▸ ⟨⟨v'.1.1⁻¹ * v, mul_mem (inv_mem v'.2) i', ?_⟩, (formLevelSubgroup h N).mul_mem (inv_mem (kn N _)) s.2⟩)⟩
      simp [j', ← j, mul_assoc]
    obtain ⟨v, j⟩ := QuotientGroup.mk_out_eq_mul (T.subgroupOf (formLevelSubgroup h N)) ⟨_, kn N s.out⟩
    rw [j]
    exact (Ho_apply_conj a v.2 (tn _ s.out.1.2 _ ((tm g).2 r))).symm.trans (by simp [mul_assoc])
  refine (k1 _).trans (.trans (congrArg _ ?_) ((b ⟨z, z1⟩).trans r))
  obtain ⟨k, k0, -, i⟩ := exists_pow_mem_of_index_ne_zero (FiniteIndex.index_ne_zero (H := V.subgroupOf α.ker)) ⟨⟨y, yU⟩, (hA _).symm.trans y0⟩
  have := (k2 (_ ^ k) i).trans (u_n (u_ho pa (ou N) (tl u)) (hy N).1 k)
  rw [map_pow, toAdd_pow] at this
  refine (smul_right_injective _ k0.ne' this).trans (mul_left_cancel₀ (p0 N) ?_)
  rw [(pa _ (ou N)).2.1, (pa _ tO).2.1, mul_neg, mul_neg, (hy N).2 _ (tl u), z2 _ u]
end ProPGrothendieck.SO.D
