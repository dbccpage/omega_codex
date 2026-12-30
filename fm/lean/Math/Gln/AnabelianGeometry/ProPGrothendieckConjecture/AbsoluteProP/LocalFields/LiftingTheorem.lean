import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E]
theorem norm_G0_apply_eq (g : G0 p) (z : Qb p) : ‖g z‖ = ‖z‖ := (spectralNorm_eq_of_equiv g z).symm
theorem profinite_of_isClosed₂ [Pf E] {H : Subgroup E} (h : IsClosed (H : Set E)) : Pf H := have := isCompact_iff_compactSpace.1 h.isCompact; inferInstance
theorem isLocallyConstant_of_mul_mem_invariant [IsTopologicalGroup E] {A : Type} {M : Subgroup E} (o : IsOpen (M : Set E)) {b : E → A} (h : ∀ x, ∀ m ∈ M, b (x * m) = b x) : IsLocallyConstant b :=
  (IsLocallyConstant.iff_exists_open b).2 fun x => ⟨_, o.leftCoset x, mem_own_leftCoset M.toSubmonoid x, by rintro _ ⟨m, u, rfl⟩; exact h x m u⟩
theorem eq_zero_of_forall_linearForm_eq_zero (K : Type) {V : Type} [Field K] [AddCommGroup V] [Module K V] (v : V) (h : ∀ l : V →ₗ[K] K, l v = 0) : v = 0 := (Module.forall_dual_apply_eq_zero_iff K v).1 h
theorem Kn_le_of_pow_mem_of_commutator_mem [IsTopologicalGroup E] {M H : Subgroup E} (o : IsOpen (M : Set E)) (h : ∀ x ∈ H, x ^ p ∈ M ∧ ∀ y ∈ H, x * y * x⁻¹ * y⁻¹ ∈ M) : CharacterKernelMod p H ≤ M := by
  rintro _ ⟨x, m, rfl⟩
  have : (M.subgroupOf H).Normal := ⟨fun a u b => by simpa [mem_subgroupOf] using mul_mem ((h b b.2).2 a a.2) u⟩
  let _ : CommGroup (H ⧸ M.subgroupOf H) := ⟨QuotientGroup.mk_surjective.forall₂.2 fun a b => mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff (a * b * (b * a)⁻¹)).2 (by
    simpa [mem_subgroupOf, mul_assoc] using (h a a.2).2 b b.2))⟩
  let _ : Module (ZMod p) (Additive (H ⧸ M.subgroupOf H)) := AddCommGroup.zmodModule (n := p) (G := Additive (H ⧸ M.subgroupOf H)) (QuotientGroup.mk_surjective.forall.2 fun a => (QuotientGroup.eq_one_iff (a ^ p)).2 (h a a.2).1)
  exact (QuotientGroup.eq_one_iff x).1 <| eq_zero_of_forall_linearForm_eq_zero (ZMod p) (Additive.ofMul (x : H ⧸ M.subgroupOf H)) fun l => (mem_iInf.1 m ⟨l.toAddMonoidHom.toMultiplicativeRight.comp (QuotientGroup.mk' _), isLocallyConstant_of_mul_mem_invariant (M := M.subgroupOf H) (o.preimage continuous_subtype_val) fun a b c => by
    simp [(QuotientGroup.eq_one_iff b).2 c]⟩)
omit [Fact p.Prime] in
theorem exists_pow_pow_mem_of_Op_eq_bot [Pf E] {P : Subgroup E} (c : IsClosed (P : Set E)) (h : ProPResidual₃ p P = ⊥) {V : Set E} (o : IsOpen V) (m : 1 ∈ V) : ∃ n, ∀ t ∈ P, t ^ p ^ n ∈ V := by
  have := profinite_of_isClosed₂ c
  obtain ⟨s, u⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed ((o.preimage (continuous_subtype_val (p := (· ∈ P)))).isClosed_compl.isCompact)
    (fun U : {U : Subgroup P | U.Normal ∧ IsOpen (U : Set P) ∧ ∃ e, U.index = p ^ e} => (U.1 : Set P)) (fun U => U.1.isClosed_of_isOpen U.2.2.1) (Set.eq_empty_of_forall_notMem fun x y =>
      y.1 (show x.1 ∈ V from (h.le ⟨x, mem_sInf.2 fun U v => Set.mem_iInter.1 y.2 ⟨U, v⟩, rfl⟩ : x.1 = 1) ▸ m))
  choose e he using fun U : s => U.1.2.2.2
  obtain ⟨n, l⟩ := Finite.exists_le e
  refine ⟨n, fun t v => by_contra fun w => Set.eq_empty_iff_forall_notMem.1 u (⟨t, v⟩ ^ p ^ n) ⟨w, Set.mem_iInter₂.2 fun U i => ?_⟩⟩
  have := U.2.1
  rw [← Nat.add_sub_cancel' (l ⟨U, i⟩), pow_add, pow_mul, ← he]
  exact pow_mem (pow_index_mem _ _) _
theorem isOpen_of_isClosed_of_relIndex_ne_zero [Pf E] {H M : Subgroup E} (o : IsOpen (H : Set E)) (c : IsClosed (M : Set E)) (h : M.relIndex H ≠ 0) : IsOpen (M : Set E) := by
  have := H.quotient_finite_of_isOpen o
  have : M.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero (by rw [← relIndex_mul_index inf_le_right, inf_relIndex_right]; exact mul_ne_zero h index_ne_zero_of_finite) (index_dvd_of_le (inf_le_left (b := H)))⟩
  exact M.isOpen_of_isClosed_of_finiteIndex c
theorem isOpen_map_of_isOpen_range₂ [Pf E] {q : E →* G0 p} (c : Continuous q) (o : IsOpen (q.range : Set (G0 p))) {M : Subgroup E} (h : IsOpen (M : Set E)) : IsOpen (M.map q : Set (G0 p)) :=
  have := M.quotient_finite_of_isOpen h
  isOpen_of_isClosed_of_relIndex_ne_zero o ((M.isClosed_of_isOpen h).isCompact.image c).isClosed (index_comap _ q ▸ ne_zero_of_dvd_ne_zero index_ne_zero_of_finite (index_dvd_of_le (le_comap_map q M)))
theorem isOpen_of_sup_eq_top_of_relIndex_ne_zero [Pf E] {S N : Subgroup E} [N.Normal] (c : IsClosed (S : Set E)) (h : (S ⊓ N).relIndex N ≠ 0) (e : S ⊔ N = ⊤) : IsOpen (S : Set E) := by
  have := (index_ne_zero_iff_finite).1 (inf_relIndex_right S N ▸ h)
  have := Finite.of_surjective (Quotient.map' Subtype.val fun a b u => QuotientGroup.leftRel_apply.2 (QuotientGroup.leftRel_apply.1 u :) : N ⧸ S.subgroupOf N → E ⧸ S)
    (QuotientGroup.mk_surjective.forall.2 fun x => by
      obtain ⟨a, u, s, v, rfl⟩ := mem_sup_of_normal_left.1 (((sup_comm N S).trans e).ge (mem_top x))
      exact ⟨⟦⟨a, u⟩⟧, (QuotientGroup.mk_mul_of_mem a v).symm⟩)
  exact isOpen_of_isClosed_of_relIndex_ne_zero (H := ⊤) isOpen_univ c (relIndex_top_right S ▸ index_ne_zero_of_finite)
end
theorem f1_of (l1 : L1) (l4 : L4) (bu : BU) : F1 := by
  intro p _ G o H ⟨c, s, k⟩
  have w := ((l1 p).2.2.2.2 (WildInertia₂ p) (by simp)).2
  have cP := (G.isClosed_of_isOpen o).inter w
  have le : CharacterKernelMod p (G ⊓ WildInertia₂ p) ≤ G ⊓ WildInertia₂ p := map_subtype_le _
  have a : ∀ g ∈ G, ∃ h ∈ H.map (.fst _ _), h * g⁻¹ ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) := fun g m => (s.ge m).elim fun x u => ⟨_, ⟨x, u.1, rfl⟩, u.2 ▸ (k x u.1).1⟩
  have := (bu p _ (G ⊓ WildInertia₂ p) cP).2.2.2.2.2.1 (eq_bot_iff.2 (((bu p _ _ w).2.2.2.2.1 _ inf_le_right).1.trans (l4 p).le)) (H.map (MonoidHom.fst (G0 p) (G0 p)) ⊓ (G ⊓ WildInertia₂ p)) inf_le_right
    ((c.isCompact.image continuous_fst).isClosed.inter cP) (le_antisymm (sup_le inf_le_right le) fun g m => (a g m.1).elim fun h u => by
      simpa using mul_mem (inv_mem (mem_sup_right u.2)) (mem_sup_left (S := H.map (.fst _ _) ⊓ (G ⊓ WildInertia₂ p)) ⟨u.1, by simpa using mul_mem (le u.2) m⟩))
  refine le_antisymm ?_ fun g m => (a g m).elim fun h u => by simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_right] using mul_mem (inv_mem (this.ge.trans inf_le_left (le u.2))) u.1
  rintro _ ⟨x, m, rfl⟩
  simpa using mul_mem (le (k x m).1).1 (s.le ⟨x, m, rfl⟩)
theorem complementOfCharacterExtension_of_localDuality (l3 : L3) (dv : LocalDualityComplement) : ComplementOfCharacterExtension := by
  intro p _ E _ _ _ q c fa o gd
  obtain ⟨⟨_, e, rfl⟩, fb, -⟩ := l3 p _ o
  have := fa.1
  refine dv p E q e _ c fa o fb rfl fun f h => ?_
  obtain ⟨b, ⟨b1, b2⟩, b3⟩ := gd f (.of_discrete f) h
  refine ⟨b, b e, ⟨b1.comp_continuous continuous_subtype_val, fun x y => b2 x y⟩, b3, ?_, fun x _ => by
    rw [div_eq_div_iff_mul_eq_mul, mul_comm, ← b2, mul_comm, ← b2, ← mul_assoc, mul_inv_cancel_left]⟩
  have : ∀ n : ℕ, ‖(b (e ^ (n + 1))).1‖ = ‖(b e).1‖ ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, b2, Units.val_mul, norm_mul, ih, pow_succ _ (n + 1)]; exact congrArg _ (norm_G0_apply_eq _ _)
  by_contra n
  exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => b (e ^ (n + 1))) (fun i j u => Nat.succ_injective (pow_right_injective₀ (norm_pos_iff.2 (b e).ne_zero) n (by
    simp only [← this, show b _ = b _ from u]))) (fun _ => Set.mem_range_self _) b1.range_finite
theorem f0_of (sm : CharacterKernelOpen) : F0 := by
  intro p _ E _ _ _ q T c o n i h
  by_contra z
  obtain ⟨S₀, a1, a2, a3⟩ := Set.Infinite.nonempty z
  refine z ?_
  have op : ∀ S : Subgroup E, IsClosed (S : Set E) ∧ S ⊓ q.ker = T ∧ S ⊔ q.ker = ⊤ → IsOpen (S : Set E) := fun S u => isOpen_of_sup_eq_top_of_relIndex_ne_zero u.1 (u.2.1 ▸ i) u.2.2
  have o0 := op _ ⟨a1, a2, a3⟩
  have := S₀.quotient_finite_of_isOpen o0
  have : S₀.FiniteIndex := finiteIndex_of_finite_quotient
  have oB := isOpen_of_isClosed_of_finiteIndex _ (S₀.normalCore_isClosed a1)
  have oW : IsOpen ((S₀ ⊓ (CharacterKernelMod p (S₀.normalCore.map q)).comap q : Subgroup E) : Set E) := o0.inter ((sm p _ (isOpen_map_of_isOpen_range₂ c o oB)).preimage c)
  have := quotient_finite_of_isOpen _ oW
  have le : ∀ S : Subgroup E, IsClosed (S : Set E) ∧ S ⊓ q.ker = T ∧ S ⊔ q.ker = ⊤ → S₀ ⊓ (CharacterKernelMod p (S₀.normalCore.map q)).comap q ≤ S := fun S u w m => by
    have t := u.2.1.ge.trans inf_le_left
    let π := QuotientGroup.mk' T
    have z : ∀ x y, x * y * x⁻¹ * y⁻¹ ∈ T → Commute (π x) (π y) := fun x y v => commutatorElement_eq_one_iff_commute.1 ((QuotientGroup.eq_one_iff _).2 v)
    have k : ∀ x ∈ S₀.normalCore, (∀ a ∈ q.ker, Commute (π x) (π a)) ∧ ∃ a ∈ q.ker, π x * π a ∈ S.map π := fun x v => ⟨fun a y => z _ _ (a2.le ⟨S₀.normalCore_le (by
      simpa [mul_assoc] using mul_mem v (S₀.normalCore_normal.1 _ (inv_mem v) a)), q.ker.mul_mem (q.normal_ker.1 a y x) (inv_mem y)⟩), by
        obtain ⟨s, v', a, y, rfl⟩ := mem_sup_of_normal_right.1 (u.2.2.ge (mem_top x))
        exact ⟨_, inv_mem y, s, v', by simp⟩⟩
    have r : ∀ x ∈ S₀.normalCore, π x ∈ S.map π → q x ∈ (S ⊓ S₀).map q := fun x v y => ⟨x, ⟨(comap_map_eq_self ((QuotientGroup.ker_mk' T).le.trans t)).le y, S₀.normalCore_le v⟩, rfl⟩
    obtain ⟨s, v, e⟩ := Kn_le_of_pow_mem_of_commutator_mem (isOpen_map_of_isOpen_range₂ c o (M := S ⊓ S₀) ((op S u).inter o0)) (by
      rintro _ ⟨x, v, rfl⟩
      obtain ⟨c1, a, y, c2⟩ := k x v
      refine ⟨map_pow q x p ▸ r _ (pow_mem v p) (by simpa only [(c1 a y).mul_pow, ← map_pow, show π (a ^ p) = 1 from (QuotientGroup.eq_one_iff _).2 (h a y).1, mul_one] using pow_mem c2 p), ?_⟩
      rintro _ ⟨x', v', rfl⟩
      obtain ⟨d1, a', y', d2⟩ := k x' v'
      have := mul_mem (mul_mem (mul_mem c2 d2) (inv_mem c2)) (inv_mem d2)
      rw [mul_inv_rev, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_assoc (π x), mul_assoc (π x), ((d1 a y).symm.mul_right (z _ _ ((h a y).2 a' y'))).mul_inv_cancel, ← mul_assoc, mul_assoc _ (π a'), mul_assoc _ _ (π a')⁻¹,
        (c1 a' y').symm.inv_right.mul_inv_cancel] at this
      simpa using r (x * x' * x⁻¹ * x'⁻¹) (mul_mem (mul_mem (mul_mem v v') (inv_mem v)) (inv_mem v')) this) m.2
    simpa using S.mul_mem v.1 (t (a2.le ⟨S₀.mul_mem (S₀.inv_mem v.2) m.1, by simp [e]⟩))
  generalize S₀ ⊓ comap q _ = W at *
  have k : ∀ S S' : Subgroup E, W ≤ S' → ((↑) : E → E ⧸ W) '' S = ((↑) : E → E ⧸ W) '' S' → S ≤ S' := fun S S' l e x m => (e.le ⟨x, m, rfl⟩).elim fun y u => by simpa using mul_mem u.1 (l (QuotientGroup.eq.1 u.2))
  exact .of_finite_image (f := fun S : Subgroup E => ((↑) : E → E ⧸ W) '' S) (Set.toFinite _) fun S u S' v e => (k _ _ (le _ v) e).antisymm (k _ _ (le _ u) e.symm)
theorem f5_of (l1 : L1) (l4 : L4) (bu : BU) (sm : CharacterKernelOpen) : F5 := by
  intro p _ G o β c s k
  obtain ⟨_, w⟩ := (l1 p).2.2.2.2 (WildInertia₂ p) (by simp)
  have := profinite_of_isClosed₂ (G.isClosed_of_isOpen o)
  refine (injective_iff_map_eq_one β).2 fun t e => by_contra fun n => ?_
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := t.1)) fun h => n (Subtype.ext h.symm)
  have := U.isNormal'
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := QuotientGroup.discreteTopology U.isOpen
  let V (i : ℕ) := (CharacterKernelMod p)^[i] ((WildInertia₂ p ⊔ U.toSubgroup).subgroupOf G)
  have v : ∀ i, V (i + 1) = CharacterKernelMod p (V i) := fun i => Function.iterate_succ_apply' _ _ _
  have a : ∀ i, IsOpen (V i : Set G) ∧ (V i).map β ≤ V i := fun i => by
    induction i with
    | zero => exact ⟨(isOpen_mono le_sup_right U.isOpen).preimage continuous_subtype_val, by rintro _ ⟨x, m, rfl⟩; simpa using (V 0).mul_mem (mem_sup_left (k x) : β x * x⁻¹ ∈ V 0) m⟩
    | succ i ih =>
      have b := (bu p G _ ((V i).isClosed_of_isOpen ih.1)).2.2.2.2
      rw [v, (b.2.2 _ β c).2]
      exact ⟨comap_map_eq_self_of_injective G.subtype_injective (CharacterKernelMod p (V i)) ▸ (b.2.2 _ G.subtype continuous_subtype_val).2 ▸
        (sm p _ (o.isOpenMap_subtype_val _ ih.1)).preimage continuous_subtype_val, (b.1 _ ih.2).2⟩
  let r := (QuotientGroup.mk' U.toSubgroup).comp G.subtype
  have cr : Continuous r := continuous_quot_mk.comp continuous_subtype_val
  have an : Antitone V := antitone_nat_of_succ_le fun i => v i ▸ map_subtype_le _
  obtain ⟨i, l⟩ := WellFoundedLT.antitone_chain_condition (f := fun i => (V i).map r) fun _ _ h => map_mono (an h)
  have := (bu p _ ((V i).map r) (isClosed_discrete _)).2.2.2.2.2.1 (eq_bot_iff.2 (((bu p _ ((WildInertia₂ p).map (QuotientGroup.mk' _)) (isClosed_discrete _)).2.2.2.2.1 _ (by
    rintro _ ⟨x, m, rfl⟩
    have := mem_map_of_mem (QuotientGroup.mk' U.toSubgroup) (show x.1 ∈ WildInertia₂ p ⊔ U.toSubgroup from an i.zero_le m)
    rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq] at this)).1.trans (by
      rw [← ((bu p _ _ w).2.2.2.2.2.2 _ _ continuous_quot_mk).1, l4 p, Subgroup.map_bot]))) ⊥ bot_le (isClosed_discrete _) (by
    rw [bot_sup_eq, ← ((bu p G _ ((V i).isClosed_of_isOpen (a i).1)).2.2.2.2.2.2 _ r cr).2, ← v]; exact (l _ i.le_succ).symm)
  refine u ((QuotientGroup.eq_one_iff t.1).1 (this.ge ⟨t, (relIndex_eq_one (H := V i) (K := (V i).comap β)).1 ?_ (show β t ∈ V i from e ▸ one_mem _), rfl⟩)) rfl
  have := (V i).quotient_finite_of_isOpen (a i).1
  have := relIndex_mul_index (map_le_iff_le_comap.1 (a i).2)
  rwa [index_comap_of_surjective _ s, mul_eq_right₀ index_ne_zero_of_finite] at this
theorem lf_of (_ : L1) (_ : L4) (_ : BU) (f1 : F1) (f2 : F2) (f4 : F4) (f5 : F5) : LF := by
  intro p _ G o H h
  obtain ⟨M, l, m⟩ := zorn_le_nonempty₀ (α := (Subgroup (G0 p × G0 p))ᵒᵈ) {H | IsExtendableCongruentPairSubgroup G H} (fun c u v y w => ⟨OrderDual.toDual (sInf (α := Subgroup _) c), f2 p G o c ⟨y, w⟩ v.symm u, fun _ => sInf_le (α := Subgroup _)⟩) H h
  change Subgroup _ at M
  obtain ⟨c, s, k⟩ := m.1.1
  have := profinite_of_isClosed₂ c
  have := profinite_of_isClosed₂ (G.isClosed_of_isOpen o)
  have e := f1 p G o M m.1.1
  let a : M →* G := ((MonoidHom.fst _ _).comp M.subtype).codRestrict G fun x => e.le ⟨x, x.2, rfl⟩
  let b := MulEquiv.ofBijective (((MonoidHom.snd _ _).comp M.subtype).codRestrict G fun x => s.le ⟨x, x.2, rfl⟩) ⟨(injective_iff_map_eq_one _).2 fun ⟨⟨t, g⟩, u⟩ v => by
    obtain rfl : g = 1 := congrArg Subtype.val v
    obtain rfl : t = 1 := by_contra fun n => (f4 p G o M t m.1 u n).elim fun N w => w.1.not_ge (m.2 w.2 w.1.le)
    rfl, fun g => (s.ge g.2).elim fun x u => ⟨⟨x, u.1⟩, Subtype.ext u.2⟩⟩
  have cb : Continuous (a.comp b.symm.toMonoidHom) := (show Continuous a from continuous_subtype_val.fst.subtype_mk _).comp (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := b.toEquiv) (continuous_subtype_val.snd.subtype_mk _))
  have sb : Function.Surjective (a.comp b.symm.toMonoidHom) := Function.Surjective.comp (g := a) (fun g => (e.ge g.2).elim fun x u => ⟨⟨x, u.1⟩, Subtype.ext u.2⟩) b.symm.surjective
  have t : ∀ g, ((a (b.symm g)).1, g.1) ∈ M := b.surjective.forall.2 fun x => by rw [b.symm_apply_apply]; exact x.2
  let β := MulEquiv.ofBijective _ ⟨f5 p G o _ cb sb fun g => (map_subtype_le _ (k _ (t g)).1).2, sb⟩
  exact ⟨⟨β, cb, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := β.toEquiv) cb⟩, fun g => l (t g)⟩
theorem liftingStatement_holds : CocycleGroupExtension := by
  intro p _ G o A _ _ _ n U _ _ oU hU c lc co
  have := profinite_of_isClosed₂ (G.isClosed_of_isOpen o)
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : ContinuousSMul G A := continuousSMul_iff_stabilizer_isOpen.2 fun a => isOpen_mono (fun g m => (hU g m).2 a) oU
  have c1 : ∀ z, c 1 z = c 1 1 := fun z => by simpa using (co 1 1 z).symm
  have c2 : ∀ x, x • c 1 1 = c x 1 := fun x => by simpa using (co x 1 1).symm
  have cc := lc.continuous
  obtain ⟨E, _, e⟩ : ∃ (E : Type) (_ : TopologicalSpace E), Nonempty (A × G ≃ₜ E) := ⟨_, _, ⟨.refl _⟩⟩
  obtain ⟨e⟩ := e
  let _ : Mul E := ⟨fun x y => e ((e.symm x).1 * (e.symm x).2 • (e.symm y).1 * c (e.symm x).2 (e.symm y).2, (e.symm x).2 * (e.symm y).2)⟩
  let _ : One E := ⟨e ((c 1 1)⁻¹, 1)⟩
  let _ : Inv E := ⟨fun x => e (((e.symm x).2⁻¹ • (e.symm x).1 * c (e.symm x).2⁻¹ (e.symm x).2 * c 1 1)⁻¹, (e.symm x).2⁻¹)⟩
  have m : ∀ x y, e x * e y = e (x.1 * x.2 • y.1 * c x.2 y.2, x.2 * y.2) := fun x y => congrArg e (by simp)
  let _ : Group E := Group.ofLeftAxioms (e.surjective.forall₃.2 fun x y z => by
      simp only [m, mul_assoc, smul_mul', mul_smul, ← co]; rw [mul_left_comm (c _ _)]) (e.surjective.forall.2 fun x => (m _ _).trans (by simp [c1 x.2]))
    (e.surjective.forall.2 fun x => by rw [← e.apply_symm_apply (e x)]; exact (m _ _).trans (congrArg e (by simp [mul_assoc])))
  have : IsTopologicalGroup E := { continuous_mul := e.continuous.comp (by fun_prop), continuous_inv := e.continuous.comp (by fun_prop) }
  have := e.compactSpace
  have := e.t2Space
  have := e.totallyDisconnectedSpace
  refine ⟨E, _, _, inferInstance, .mk' (fun x => (e.symm x).2) (e.surjective.forall₂.2 fun x y => by simp [m]), .mk' (fun a => e (a / c 1 1, 1)) fun a b => (m _ _).trans (by simp [mul_div_right_comm, mul_assoc]) |>.symm,
    fun x => e (1, x), continuous_subtype_val.comp e.symm.continuous.snd, by fun_prop, fun a b h => by simpa using h, Subgroup.ext (e.surjective.forall.2 fun x =>
      ⟨fun h => ⟨x.1 * c 1 1, congrArg e (Prod.ext (by simp) (by simpa [eq_comm] using h))⟩, fun ⟨a, h⟩ => by simp [← h]⟩), le_antisymm (by rintro _ ⟨x, rfl⟩; exact Subtype.prop _) fun g h => ⟨e (1, ⟨g, h⟩), by simp⟩,
    fun x => ⟨by simp, fun a => by simp [m, c1 x, smul_div', c2], fun y => by simp [m, c1 (x * y)]⟩⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
