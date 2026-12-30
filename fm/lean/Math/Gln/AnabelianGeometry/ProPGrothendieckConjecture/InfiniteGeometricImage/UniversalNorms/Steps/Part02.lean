import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.GradedPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.OpenImage

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.H Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
theorem isClosed_of_relIndex_ne_zero {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] {N M : Subgroup A} (c : IsClosed (N : Set A)) (l : N ≤ M) (i : N.relIndex M ≠ 0) : IsClosed (M : Set A) := by
  have := Nat.finite_of_card_ne_zero i
  convert isClosed_iUnion_of_finite fun q : M ⧸ N.subgroupOf M => c.preimage (continuous_const_mul q.out.1⁻¹) using 1
  exact Set.ext fun x => ⟨fun m => Set.mem_iUnion.2 ⟨(⟨x, m⟩ : M), (QuotientGroup.eq (s := N.subgroupOf M) (b := ⟨x, m⟩)).1 (QuotientGroup.out_eq' _)⟩, fun m => (Set.mem_iUnion.1 m).elim fun q h => by simpa using mul_mem q.out.2 (l h)⟩
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem universalNorms_step_of_pa {I} (hI : IsIntersectionPairingFamily (Y := Y) I) {a : Y.Q} (o : a ≠ 1) : ∃ b ≠ 1, ¬ Og a b := by
  by_contra! H
  obtain ⟨O, cr, s⟩ := C.exists_Cr_subset_of_isOpen Y (isOpen_compl_singleton (x := a)) o.symm
  have := C.normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  let W := Subgroup.zpowers a ⊔ O
  have oW : IsOpen (W : Set Y.Q) := Subgroup.isOpen_mono le_sup_right cr.1
  have m : a ∈ W := Subgroup.mem_sup_left (Subgroup.mem_zpowers a)
  have cy : ∀ b : Y.Q, b ∈ AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc b := fun b => Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers b)
  obtain ⟨h, x, l, sf, bs⟩ := C.exists_surface_generators_dual_basis Y oW
  have z : ∀ i, l i a = 0 := fun i => by
    obtain ⟨b, u, e⟩ := ((hI W oW).1 _).1 (bs.1 i).1
    rw [← e, (hI W oW).2.1, neg_eq_zero]
    by_cases b1 : b = 1
    · exact u_cm hI oW (b1 ▸ .one_right _)
    · exact kf_z hI oW (t := 1) (t' := 1) (H b b1) b1 (cy b) o (cy a) ⟨by simpa using cy b, u⟩ ⟨by simpa using cy a, m⟩
  obtain ⟨e, he⟩ := Y.pro ⟨O, cr.1⟩
  let π := ((QuotientGroup.mk' O).comp W.subtype).rangeRestrict
  obtain ⟨f, f1, -⟩ := C.exists_surjective_zmod_le_ker_of_isPGroup ((IsPGroup.of_card he).to_subgroup ((QuotientGroup.mk' O).comp W.subtype).range) (H := ⊥) fun t => s ((QuotientGroup.eq_one_iff a).1 (congrArg Subtype.val (t.ge (Subgroup.mem_top (π ⟨a, m⟩))))) rfl
  let t : W →* Multiplicative (ZMod p) := .mk' (fun y => ofAdd (∑ i, PadicInt.toZMod (l i y) * (f (π (x i))).toAdd)) fun y y' => by
    simp only [Subgroup.coe_mul, (bs.1 _).1.2.2 _ y.2 _ y'.2, map_add, add_mul, Finset.sum_add_distrib, ofAdd_add]
  have tx : ∀ j, t (x j) = f (π (x j)) := fun j => by cases j <;> simp [-ofAdd_sum, t, show ∀ i j, l i (x j) = if i = j then 1 else 0 from fun i => (bs.1 i).2.2, apply_ite PadicInt.toZMod]
  have := (sf.2.2 _ (IsPGroup.of_card (n := 1) (by simp)) _ _ ((ProSigmaSurfaceGroups.rel_comp_map t _ _).trans ((congrArg t sf.2.1).trans t.map_one))).unique (y₁ := t) (y₂ := f.comp π)
    ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => (SurfaceGroupOuterActions.C.isLocallyConstant_toZMod₃.continuous.comp ((bs.1 i).1.1.comp continuous_subtype_val)).mul continuous_const)), rfl, rfl⟩
    ⟨(IsLocallyConstant.desc π Subtype.val ((ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ O cr.1).comp_continuous continuous_subtype_val) Subtype.val_injective).comp f, funext fun j => (tx _).symm, funext fun j => (tx _).symm⟩
  have k : W ≤ (f.comp π).ker.map W.subtype := sup_le (Subgroup.zpowers_le.2 ⟨⟨a, m⟩, show f.comp π _ = 1 by rw [← this]; simp [t, z], rfl⟩)
    fun y u => ⟨⟨y, Subgroup.mem_sup_right u⟩, (congrArg f (Subtype.ext ((QuotientGroup.eq_one_iff y).2 u))).trans (map_one f), rfl⟩
  obtain ⟨y, e⟩ := f1.comp (MonoidHom.rangeRestrict_surjective _) (ofAdd 1)
  obtain ⟨y', u, v⟩ := k y.2
  exact one_ne_zero (α := ZMod p) (e.symm.trans (Subtype.ext v ▸ u))
theorem exists_cp_subgroup_mem_relIndex_ne_zero {k : MulAut Y.Q} (c : Continuous k) (h : ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, EqOnHomology O (pb (k ^ n)) 1) : ∃ G, IsCompactOverInner G ∧ k ∈ G ∧ (∀ k ∈ G, Continuous k) ∧ ∀ O, IsOpenCharacteristicSubgroup O → (HomologyTrivialStabilizer p G O).relIndex G ≠ 0 := by
  obtain ⟨A, _, _, _, _, _, K, ki, kc, lift, into⟩ := IR.exists_compact_continuous_aut_group (SurfaceGroupOuterActions.A.endomorphismsEquicontinuous_of_proP (C.proP_surfaceGroup Y) Y.sf)
  obtain ⟨u, rfl⟩ := lift k c
  obtain ⟨J, -, hJ⟩ := into Y.Q MulAut.conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop)
  have k1 : ∀ e, Continuous (K e) := fun e => kc.comp (.prodMk_right e)
  let D := (J.range ⊔ Subgroup.zpowers u).topologicalClosure
  have le := (J.range ⊔ Subgroup.zpowers u).le_topologicalClosure
  refine ⟨D.map K, ⟨by rintro _ ⟨q, rfl⟩; exact ⟨J q, le (Subgroup.mem_sup_left ⟨q, rfl⟩), hJ q⟩, D, _, _, inferInstance, isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact, K.comp D.subtype,
    kc.comp (continuous_subtype_val.prodMap continuous_id), by rw [MonoidHom.range_comp, Subgroup.range_subtype]⟩, ⟨u, le (Subgroup.mem_sup_right (Subgroup.mem_zpowers u)), rfl⟩, by rintro _ ⟨e, -, rfl⟩; exact k1 e, fun V c z => ?_⟩
  let N := (HomologyTrivialStabilizer p ⊤ V).comap K
  have mD : ∀ e, e ∈ N ↔ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → l ∘ K e = l := fun e => mem_nn_iff.trans ⟨fun h => h.2.2, fun h => ⟨trivial, apply_mem_iff_of_cr c (k1 e), h⟩⟩
  have : N.Normal := ⟨fun e m g => (mD _).2 fun l h => funext fun y => by simpa using congrFun ((mD e).1 m _ (C.isForm_comp_of_isOpenInvariant h (k1 g) (C.Ke_of_Cr c (k1 g)))) (K g⁻¹ y)⟩
  have : J.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨K g q, ki (by ext; simp [hJ])⟩⟩
  have cN : IsClosed (N : Set A) := by
    simp only [show (N : Set A) = {e | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → l ∘ K e = l} from Set.ext mD, Set.ofPred_forall, funext_iff]
    exact isClosed_iInter fun l => isClosed_iInter fun h => isClosed_iInter fun y => isClosed_eq (h.1.comp (kc.comp (.prodMk_left y))) continuous_const
  have := V.quotient_finite_of_isOpen c.1
  have i : N.relIndex (N ⊔ J.range ⊔ Subgroup.zpowers u) ≠ 0 := Subgroup.relIndex_ne_zero_trans (K := N ⊔ J.range) (fun z => by
    rw [Subgroup.relIndex_sup_left, ← Subgroup.index_comap] at z
    refine V.index_ne_zero_of_finite (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun q v => (mD _).2 fun l h => funext fun y => ?_))
    by_cases w : y ∈ V
    · have := h.2.2 _ (mul_mem (mul_mem v w) (inv_mem v)) _ v
      rw [inv_mul_cancel_right, h.2.2 _ v _ w, add_comm] at this
      rw [hJ]; exact (add_right_cancel this).symm
    · exact (h.2.1 _ (mt (apply_mem_iff_of_cr c (k1 _) y).1 w)).trans (h.2.1 _ w).symm) (by
    obtain ⟨n, n0, e⟩ := h V c
    rw [Subgroup.relIndex_sup_left, ← QuotientGroup.ker_mk' (N ⊔ J.range), Subgroup.relIndex_ker, MonoidHom.map_zpowers, Nat.card_zpowers]
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0.bot_lt, (QuotientGroup.eq_one_iff (u ^ n)).2 (Subgroup.mem_sup_left ((mD _).2 (map_pow K u n ▸ e)))⟩).orderOf_pos.ne')
  rw [← Subgroup.relIndex_comap] at z
  have := Subgroup.relIndex_eq_zero_of_le_left (H := N ⊓ D) (fun e a => by exact ⟨⟨e, a.2, rfl⟩, a.1.2⟩) z
  rw [Subgroup.inf_relIndex_right] at this
  exact i (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.topologicalClosure_minimal _ (sup_le_sup_right le_sup_right _) (isClosed_of_relIndex_ne_zero cN (le_sup_left.trans le_sup_left) i)) this)
theorem lf_of (pa : C.IntersectionNumbers) (v1 : V1) (v3 : V3) (v4 : V4) : SO.LF := by
  intro p _ Y k c h
  by_contra! H
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily pa Y
  obtain ⟨G, cp, m, kc, ix⟩ := exists_cp_subgroup_mem_relIndex_ne_zero c h
  have a1 : (In Y).relIndex G = 0 := by_contra fun z => let ⟨n, a, _, b⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero z m; H n a.ne' b.1
  have a2 : ∀ k ∈ G, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u := fun k m u t => by
    obtain ⟨n, a, -, b, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (ix ⊤ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩) m
    have pw : ∀ n : ℕ, HasMultiplier₂ (k ^ n) (u ^ n) := fun n => n.rec ⟨continuous_id, fun l m _ _ => by simp [om]⟩ fun n i => ⟨C.continuous_coe_pow t.1 _, fun l m x y => by
      rw [pow_succ' u, Units.val_mul, mul_assoc, ← i.2 l m x y, pow_succ]; exact t.2 (l.comp (k ^ n).toMonoidHom) (m.comp (k ^ n).toMonoidHom) (x.comp i.1) (y.comp i.1)⟩
    have e : ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, (l ((k ^ n) y)).toAdd = (l y).toAdd := fun l x y =>
      C.zC_injective (congrFun ((mem_nn_iff.1 b).2.2 _ (C.isForm_padicComplex_comp (m := fun y => (l y).toAdd) ⟨x, fun _ o => (o trivial).elim, fun y _ z _ => by simp⟩)) y)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, a, Units.ext (multiplier_unique_of_form_scaling (pw n) fun l m x y => by simp only [om, Function.comp, e l x, e m y, Units.val_one, one_mul])⟩
  have nd : ∀ x ≠ 1, HoldsForPowersOnAllLayers p G x := fun x o => ⟨o, fun O n r _ => ⟨_, inf_le_left, ix O r, fun k m => ⟨(mem_nn_iff.1 m).2.1, fun l l' a b => by
    rw [show l (k _) = l _ from C.zC_injective (congrFun ((mem_nn_iff.1 m).2.2 _ (C.isForm_padicComplex_comp a)) _), show l' (k _) = l' _ from C.zC_injective (congrFun ((mem_nn_iff.1 m).2.2 _ (C.isForm_padicComplex_comp b)) _)]⟩⟩⟩
  have ar : ∀ a, HoldsForPowersOnAllLayers p G a → ∃ b, HoldsForPowersOnAllLayers p G b ∧ ¬ Og a b := fun a t => (universalNorms_step_of_pa hI t.1).imp fun b => .imp_left (nd b)
  obtain ⟨⟨T, hT⟩, U, cr, -, lo⟩ := v4 p Y G cp a1 a2 ar
  have := U.quotient_finite_of_isOpen cr.1
  have fw : ∀ F, IsVertexSubgroup G F → ∃ f : U →* Multiplicative ℤ_[p], f ≠ 1 ∧ ∀ a : U, a.1 ∈ F → f a = 1 := fun F v => by
    obtain ⟨-, -, F', v', n⟩ := lo U le_rfl cr.1 F v
    obtain ⟨⟨y, l, s, d⟩, -⟩ := lo U le_rfl cr.1 F' v'
    have t := u_ho hI cr.1 (y 0).2
    refine ⟨.mk' (fun z => ofAdd (I U (y 0) z)) fun z z' => congrArg ofAdd (t.2.2 _ z.2 _ z'.2), fun e => d (Matrix.det_eq_zero_of_column_eq_zero 0 fun i => ?_),
      fun a m => ((hI U cr.1).2.1 _ _).trans (neg_eq_zero.2 ((pairing_zero_iff hI cr.1).1 (((v3 p Y G cp a1 a2 ar F F' U v v' cr.1).2 n).1 a m _ (s 0).1)))⟩
    obtain ⟨z, u, r⟩ := ((hI U cr.1).1 (lex fun z => (l i z).toAdd)).1 ⟨continuous_extension_by_zero cr.1 (s i).2, fun _ => lex_out _, fun a u b w => (lex_in _ (⟨a, u⟩ * ⟨b, w⟩)).trans (by rw [map_mul, toAdd_mul, lex_in _ ⟨a, u⟩, lex_in _ ⟨b, w⟩])⟩
    exact (lex_in (fun z => (l i z).toAdd) (y 0)).symm.trans (r ▸ ((hI U cr.1).2.1 _ _).trans (neg_eq_zero.2 (DFunLike.congr_fun e ⟨z, u⟩)))
  choose F q v e r using fun i : {i : T × Y.Q ⧸ U // ∃ F q, IsVertexSubgroup G F ∧ F.map (MulAut.conj q).toMonoidHom = i.1 ∧ (q : Y.Q ⧸ U) = i.2} => i.2
  choose f f2 f3 using fun i => fw _ (v i)
  have tf : ∀ i (y : U) (n : ℕ), n ≠ 0 → f i (y ^ n) = 1 → f i y = 1 := fun i y n a b => by
    rw [map_pow] at b
    exact (smul_eq_zero.1 ((toAdd_pow _ _).symm.trans (congrArg toAdd b))).resolve_left a
  have cv : ∀ y : U, y.1 ≠ 1 → ∃ i, f i y = 1 := fun y o => by
    obtain ⟨b, -, t⟩ := universalNorms_step_of_pa hI o
    simp only [Og, not_forall] at t
    obtain ⟨O, c, g, n, t⟩ := t
    have s := mt (fun h => (pairing_zero_iff hI c.1).2 (u_cm hI c.1 h)) t
    obtain ⟨-, -, E, w, m, -⟩ := v1 p Y G cp a1 a2 O (y ^ n) (g * b ^ n * g⁻¹) c.1 (nd _ fun e => s (by rw [e]; exact .one_left _)) (nd _ fun e => s (by rw [e]; exact .one_right _)) t
    obtain ⟨x, u⟩ := hT E w
    let i : {i : T × Y.Q ⧸ U // ∃ F q, IsVertexSubgroup G F ∧ F.map (MulAut.conj q).toMonoidHom = i.1 ∧ (q : Y.Q ⧸ U) = i.2} := ⟨(⟨_, u⟩, x), E, x, w, rfl, rfl⟩
    obtain ⟨a, b, d⟩ := (e i).ge ⟨_, m, rfl⟩
    have := f3 i (⟨_, QuotientGroup.eq.1 (r i)⟩ * y ^ n * ⟨_, QuotientGroup.eq.1 (r i)⟩⁻¹) (by
      rw [show a = (q i)⁻¹ * (x * y ^ n * x⁻¹) * q i by rw [← show q i * a * (q i)⁻¹ = x * y ^ n * x⁻¹ from d]; group] at b
      simpa [mul_assoc] using b)
    exact ⟨i, tf i y n (fun e => s (by rw [e, pow_zero]; exact .one_left _)) (by rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this)⟩
  obtain ⟨h, x, l, sf, bs⟩ := C.exists_surface_generators_dual_basis Y cr.1
  obtain ⟨i₀, -⟩ := cv (x (.inl ⟨0, zero_lt_two.trans_le sf.1⟩)) fun e => by
    have := u_n (bs.1 (.inl ⟨0, zero_lt_two.trans_le sf.1⟩)).1 U.one_mem 0
    rw [pow_zero, zero_smul, ← e] at this
    simpa using ((bs.1 _).2.2 _).symm.trans this
  obtain ⟨i, -, t⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := fun i => (f i).ker) (g := 1) (s := Set.toFinite Set.univ |>.toFinset) (Set.eq_univ_of_forall fun y => by
    by_cases o : y.1 = 1
    · exact Set.mem_iUnion₂.2 ⟨i₀, (Set.Finite.mem_toFinset _).2 trivial, by simp [show y = 1 from Subtype.ext o]⟩
    · obtain ⟨i, t⟩ := cv y o
      exact Set.mem_iUnion₂.2 ⟨i, (Set.Finite.mem_toFinset _).2 trivial, by simpa using t⟩)
  exact f2 i (MonoidHom.ext fun y => tf i y _ t.index_ne_zero ((f i).ker.pow_index_mem y))
end ProPGrothendieck.SO.U
