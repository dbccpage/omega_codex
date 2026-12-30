import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.WeightsGiveGoodLayersStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Filter Topology Function Multiplicative ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.M
variable {p : ℕ} [hp : Fact p.Prime] {Q E G : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G] {k : E →* MulAut Q}
theorem weights_comp_surjective [MeasureValuedCocycles.Pf E] [MeasureValuedCocycles.Pf G] (f : G →* E) (c : Continuous f) (s : Surjective f) (kw : Kw p k) : Kw p (k.comp f) := fun O => by
  have o := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).isOpenMap
  obtain ⟨d, t, u, u0, H⟩ := kw ⟨O.toSubgroup.map f, o _ O.isOpen⟩
  let r := f.subgroupMap O.toSubgroup
  have rs := f.subgroupMap_surjective O.toSubgroup
  choose t' e using fun i => rs (t i)
  refine ⟨d, t', u, u0, fun w θ ct ⟨F, m, q⟩ => ?_⟩
  obtain ⟨F', m', q'⟩ : ∃ F' ∈ CoefficientGermsOfWeight p k w, F =ᶠ[𝓝 1] F' ∘ f := Submodule.span_induction (fun _ ⟨n, V, l, y, z, a, b, h⟩ => ⟨_, Submodule.subset_span ⟨n, V, l, y, z, a, b, .rfl⟩, h.trans (.of_forall fun e => by simp)⟩) ⟨0, zero_mem _, .rfl⟩
    (fun _ _ _ _ ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, add_mem a a', b.add b'⟩) (fun x _ _ ⟨_, a, b⟩ => ⟨_, Submodule.smul_mem _ x a, b.const_smul x⟩) m
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 q')
  replace hV g (m : g ∈ V) : F g = F' (f g) := interior_subset (s := {g | F g = F' (f g)}) (hV m)
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  obtain ⟨M, M0, hM⟩ : ∃ M ≠ 0, ∀ g : G, g ^ M ∈ V := ⟨_, V.toSubgroup.index_ne_zero_of_finite, V.toSubgroup.pow_index_mem⟩
  obtain ⟨ϑ, h⟩ : ∃ ϑ : _ →* ℂ_[p]ˣ, ∀ g, ϑ (r g) = θ g ^ M := ⟨r.liftOfSurjective rs ⟨θ.toHomUnits ^ M, fun g z => Units.ext ((map_pow θ g M).symm.trans ((q _).trans ((hV _ (hM g)).trans (.trans (by
    rw [map_pow, show f g = 1 from congrArg Subtype.val z, one_pow, f.map_one]) ((hV 1 V.one_mem).symm.trans ((q 1).symm.trans θ.map_one))))))⟩, fun g => congrArg Units.val (r.liftOfRightInverse_comp_apply _ _ _ g)⟩
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have rc : Continuous r := (c.comp continuous_subtype_val).subtype_mk _
  have pw (n : ℕ) : F' ^ n ∈ CoefficientGermsOfWeight p k (w * n) := n.rec (Submodule.subset_span ⟨0, nofun, nofun, nofun, nofun, nofun, by simp, .of_forall fun _ => by simp⟩) fun n i => by simpa [pow_succ, mul_add] using mul_mem_weight_germs i m'
  have := H (w * M) ((Units.coeHom _).comp ϑ) ((rc.isClosedMap.isQuotientMap rc rs).continuous_iff.2 ((ct.pow M).congr fun g => (h g).symm)) ⟨extend Subtype.val (ϑ ·) 0, sub_add_cancel (extend Subtype.val (ϑ · : _ → ℂ_[p]) 0) (F' ^ M) ▸ add_mem (mem_weight_germs_of_eventually_zero _ _ (mem_of_superset
    (f.map_one ▸ o.image_mem_nhds (V.toOpenSubgroup ⊓ O).mem_nhds_one) (by
      rintro _ ⟨g, m, rfl⟩
      exact sub_eq_zero.2 ((Subtype.val_injective.extend_apply _ _ (r ⟨g, m.2⟩)).trans ((h _).trans (congrArg (· ^ M) ((q _).trans (hV g m.1)))))))) (pw M), fun g => (Subtype.val_injective.extend_apply _ _ g).symm⟩
  refine .of_pow ?_ M0
  convert this using 1
  rw [mul_pow, pow_right_comm, ← Finset.prod_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast (u ^ (-w)), ← zpow_mul, neg_mul]
  exact congrArg (· ^ 2 * _) (Finset.prod_congr rfl fun i _ => (h _).symm.trans (congrArg (ϑ · |>.1) (e i)))
theorem weights_restrict_openSubgroup [MeasureValuedCocycles.Pf E] [IsTopologicalGroup Q] (kw : Kw p k) {V : OpenSubgroup Q} {b : E →* MulAut V.toSubgroup} (h : ∀ e y, (b e y : Q) = k e y) : Kw p b := by
  have : MeasureValuedCocycles.Pf (⊤ : OpenSubgroup E).toSubgroup := CuspidalExtension.profinite_openSubgroup ⊤
  have := weights_comp_surjective ((MonoidHom.id E).codRestrict (⊤ : OpenSubgroup E).toSubgroup fun _ => trivial) (continuous_id.subtype_mk _) (fun e => ⟨e, rfl⟩) (weight_condition_restrict_open (β := b.comp (Subgroup.subtype _)) (fun e => h e) kw)
  rwa [show (b.comp _).comp _ = b from MonoidHom.ext fun _ => rfl] at this
theorem frequently_nontrivial_on_secondHomology [IsTopologicalGroup Q] (kw : Kw p k) {g} {x y : Fin g → Q} (s : IsProPSurfaceGroup p x y) : ∃ᶠ e in 𝓝 1, ¬ AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp x) (tp y) (k e) 1 := fun h => by
  obtain ⟨d, t, u, u0, H⟩ := kw ⊤
  obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one s
  have z {l : Q →* Multiplicative ℤ_[p]} (c : Continuous l) y : (fun e => zC p (l (k e y)).toAdd) ∈ CoefficientGermsOfWeight p k (1 : ℤˣ) := mem_weight_germs_of_additiveOn ⊤ (l := fun y => zC p (l y).toAdd) ⟨(SurfaceActionWeightCriterion.isometry_zC (p := p)).continuous.comp c, fun _ n => (n trivial).elim, by simp⟩ y 1 (by simp)
  let F (e : E) := zC p (om p (k e ∘ x) (k e ∘ y) l m)
  have a : F ∈ CoefficientGermsOfWeight p k 2 := by
    convert sum_mem fun i (_ : i ∈ Finset.univ) => sub_mem (mul_mem_weight_germs (z cl (x i)) (z cm (y i))) (mul_mem_weight_germs (z cl (y i)) (z cm (x i))) using 1
    exacts [rfl, funext fun e => by simp [F, om]]
  have b : 1 - F ∈ CoefficientGermsOfWeight p k 2 := mem_weight_germs_of_eventually_zero _ _ (h.mono fun e a => sub_eq_zero.2 ((congrArg (zC p) (((SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul x y _ _).1 (not_not.1 a) l m cl cm).trans (by rw [o, one_mul]))).trans (map_one _)).symm)
  have := H 2 1 continuous_const ⟨1, by simpa using add_mem b a, fun _ => rfl⟩
  simp only [MonoidHom.one_apply, Finset.prod_const_one, one_pow, one_mul] at this
  replace := Units.isOfFinOrder_val.1 ((Injective.isOfFinOrder_iff (f := (zC p).toMonoidHom) (SurfaceActionWeightCriterion.isometry_zC (p := p)).injective).1 this)
  rw [zpow_neg, isOfFinOrder_inv_iff, zpow_ofNat] at this
  exact u0 (this.of_pow two_ne_zero)
theorem continuous_padicInt_toZMod₅ : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := continuous_of_continuousAt_zero PadicInt.toZMod.toAddMonoidHom (tendsto_nhds_of_eventually_eq (mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun z m =>
  (PadicInt.ker_toZMod.ge (PadicInt.mem_nonunits.2 (mem_ball_zero_iff.1 m))).trans (map_zero _).symm))
theorem exists_surface_generators_of_openSubgroup (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (O : OpenSubgroup Y.Q) : ∃ a b : Fin (O.toSubgroup.index * (Y.g - 1) + 1) → O.toSubgroup, IsProPSurfaceGroup p a b := by
  obtain ⟨s1, s2⟩ := SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O.toSubgroup
  obtain ⟨n, x, sy⟩ := s1 O.isOpen
  rw [← (s2 n x sy).1]
  obtain ⟨-, z, -, sf⟩ := sy
  exact ⟨_, _, sf⟩
theorem exists_root_of_inner_on_proper_layer {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V : OpenSubgroup Y.Q} [V.toSubgroup.Normal] (n : V.toSubgroup.index ≠ 1) : ∃ (a : Y.Q) (m : a ^ p ∈ V) (l : V.toSubgroup →* Multiplicative ℤ_[p]), Continuous l ∧ (∀ z, l (MulAut.conjNormal a z) = l z) ∧ ¬ (p : ℤ_[p]) ∣ (l ⟨_, m⟩).toAdd := by
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  obtain ⟨e, i⟩ := Y.pro V
  obtain ⟨c, o⟩ := exists_prime_orderOf_dvd_card' (G := Y.Q ⧸ V.toSubgroup) p (i.symm.subst (motive := (p ∣ ·)) (dvd_pow_self p fun z => n (by simp [i, z])))
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ c
  let A := Subgroup.zpowers (QuotientGroup.mk' V.toSubgroup a)
  have le : V.toSubgroup ≤ A.comap (QuotientGroup.mk' _) := fun y m => show _ ∈ A from ((QuotientGroup.eq_one_iff y).2 m).symm.subst (motive := (· ∈ A)) A.one_mem
  let U : OpenSubgroup Y.Q := ⟨_, Subgroup.isOpen_mono le V.isOpen⟩
  obtain ⟨x, y, s⟩ := exists_surface_generators_of_openSubgroup Y U
  let ε : A ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq (p := p) ((Nat.card_zpowers _).trans o) (by simp)
  let χ : U.toSubgroup →* Multiplicative (ZMod p) := ε.toMonoidHom.comp ((QuotientGroup.mk' _).subgroupComap A)
  have k z : χ z = 1 ↔ z.1 ∈ V := (ε.map_eq_one_iff (x := ⟨_, z.2⟩)).trans (Subtype.ext_iff.trans (QuotientGroup.eq_one_iff z.1))
  obtain ⟨L, cL, l1, l2⟩ := FinitelyGeneratedFields.et_ex s (fun i => (χ (x i)).toAdd.val) fun i => (χ (y i)).toAdd.val
  have := QuotientGroup.discreteTopology V.isOpen
  have q : (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp L = χ := (s.2.2 _ (IsPGroup.of_card (n := 1) (by simp)) (χ ∘ x) (χ ∘ y) (by simp [rel])).unique
    ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_padicInt_toZMod₅.comp cL), funext fun i => toAdd.injective (by simp [l1]), funext fun i => toAdd.injective (by simp [l2])⟩
    ⟨(IsLocallyConstant.of_discrete ε).comp_continuous ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _), rfl, rfl⟩
  replace k z : (p : ℤ_[p]) ∣ (L z).toAdd ↔ z.1 ∈ V := by rw [← k, ← q, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; rfl
  have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  choose l hl using fun z : V.toSubgroup => (k ⟨z, le z.2⟩).2 z.2
  let a' : U.toSubgroup := ⟨a, Subgroup.mem_zpowers _⟩
  refine ⟨a, (k (a' ^ p)).1 (by simp), .mk' (ofAdd <| l ·) fun u v => toAdd.injective <| mul_left_cancel₀ p0 ((hl _).symm.trans ((congrArg toAdd (map_mul L ⟨u, le u.2⟩ ⟨v, le v.2⟩)).trans ((congrArg₂ (· + ·) (hl u) (hl v)).trans (mul_add ..).symm))),
    ((continuous_const_mul (p : ℤ_[p])).isClosedEmbedding (mul_right_injective₀ p0)).isInducing.continuous_iff.2 ((cL.comp (continuous_inclusion le)).congr hl), fun z => toAdd.injective <| mul_left_cancel₀ p0 ((hl _).symm.trans (.trans
      (show (L (a' * ⟨z, le z.2⟩ * a'⁻¹)).toAdd = _ by simp) (hl z))), fun d => hp.out.ne_one (o.symm.trans (orderOf_eq_one_iff.2 ((QuotientGroup.eq_one_iff a).2 ((k a').1 (d.trans (mul_left_cancel₀ p0 ((hl _).symm.trans
        (show (L (a' ^ p)).toAdd = _ by simp))).dvd)))))⟩
theorem exists_openSubgroup_six_le_index (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∃ U : OpenSubgroup Y.Q, ∀ V ≤ U, 6 ≤ V.toSubgroup.index := by
  obtain ⟨l, cl, l1, -⟩ := FinitelyGeneratedFields.et_ex Y.sf 1 1
  let χ := (PadicInt.toZModPow (p := p) 2).toAddMonoidHom.toMultiplicative.comp l
  refine ⟨⟨χ.ker, ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ 2).comp_continuous (continuous_toAdd.comp cl)).isOpen_fiber 0⟩, fun V le => ?_⟩
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  refine .trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le (K := χ.ker) le))
  rw [Subgroup.index_ker, (MonoidHom.range_eq_top (f := χ)).2 fun z => ⟨Y.a ⟨0, two_pos.trans_le Y.sf.1⟩ ^ z.toAdd.val, toAdd.injective (by simp [χ, l1])⟩, Subgroup.card_top, Nat.card_congr toAdd, Nat.card_zmod]
  have := hp.out.two_le.lt_of_ne' Y.odd
  nlinarith
omit hp
set_option maxHeartbeats 600000 in
theorem weights_give_good_layers_of_bigImage (bg : BigImageOnProperLayers) (nt : NoLineKeepsTracesUnderWeights) : WeightsGiveGoodLayers := by
  intro p hp Y E _ _ _ k ck kw inn G _ _ _ f c s
  refine (exists_openSubgroup_six_le_index Y).imp fun U h V le ch => ⟨h V le, fun b be => ?_⟩
  have i := h V le
  replace kw : Kw p b := weights_restrict_openSubgroup (weights_comp_surjective f c s kw) be
  obtain ⟨x, y, sf⟩ := exists_surface_generators_of_openSubgroup Y V
  let Z : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := V.toSubgroup, q4 := isCompact_iff_compactSpace.1 V.isClosed.isCompact, g := _, a := x, b := y, odd := Y.odd, pro := SurfaceActionWeightCriterion.exists_index_eq_prime_pow_of_isOpen Y _ V.isOpen, sf := sf }
  have cb : Continuous fun z : G × V.toSubgroup => b z.1 z.2 := continuous_induced_rng.2 ((ck.comp (c.prodMap continuous_subtype_val)).congr fun z => (be z.1 z.2).symm)
  have aw {T} (h : ForAllWeightedActions T) : T p Z G b := h p Z G b cb kw (Nat.succ_le_succ (i.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt Y.sf.1))))
  have : V.toSubgroup.Normal := ⟨fun u o g => (ch (MulAut.conj g) (show Continuous (g * · * g⁻¹) by fun_prop) u).2 o⟩
  obtain ⟨a, m, l, cl, u, v⟩ := exists_root_of_inner_on_proper_layer (V := V) (by omega)
  obtain ⟨e, q⟩ := inn ⟨a, rfl⟩
  obtain ⟨e, rfl⟩ := s e
  replace q : b e = MulAut.conjNormal a := MulEquiv.ext fun z => Subtype.ext ((be e z).trans (DFunLike.congr_fun q z.1))
  exact ⟨aw bg ⟨e, ⟨_, m⟩, l, cl, by rw [q, ← map_pow]; exact MulEquiv.ext fun _ => Subtype.ext rfl, fun z => by rw [q, u], v⟩, aw nt, fun _ _ _ => frequently_nontrivial_on_secondHomology kw⟩
end ProPGrothendieck.BigImage₂
