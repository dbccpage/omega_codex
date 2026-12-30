import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InertiaFixesConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.FrattiniOpen
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Hall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Assembly.Average
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.RescaledMark
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem index_eq_pow_of_tendsto_pow_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (h : ∀ x : G, Tendsto (fun n : ℕ => x ^ p ^ n) atTop (𝓝 1)) (U : OpenSubgroup G) :
    ∃ e, U.toSubgroup.index = p ^ e := by
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := ⟨U.toSubgroup.index_ne_zero_of_finite⟩
  have o : IsOpen (U.toSubgroup.normalCore : Set G) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ U.isClosed)
  have g : IsPGroup p (G ⧸ U.toSubgroup.normalCore) := fun x => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, m⟩ := ((h x).eventually (o.mem_nhds (one_mem _))).exists
    exact ⟨n, (QuotientGroup.eq_one_iff _).2 m⟩
  obtain ⟨e, he⟩ := g.exists_card_eq
  obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow hp.out).1 ((Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le).trans (dvd_of_eq he))
  exact ⟨d, hd⟩
theorem torsion_padicUnits_isOfFinOrder_iff_pow_pred_eq_one (p2 : p ≠ 2) (u : ℤ_[p]ˣ) : IsOfFinOrder u ↔ u ^ (p - 1) = 1 := by
  refine ⟨fun h => OrbifoldSurfaceGroup.padicUnit_eq_one_of_isOfFinOrder p2 _ h.pow ?_, fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, by have := hp.out.two_le; omega, h⟩⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero, Units.val_pow_eq_pow_val, map_pow]
  exact ZMod.pow_card_sub_one_eq_one (u.isUnit.map _).ne_zero
theorem irreducible_layer_of_homologically_trivial_mem {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {G G' : Set (Q → Q)} (h : ∀ c ∈ G, ∃ s : MulAut Q, ⇑s = c ∧
    ((∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (s y) = l y) → c ∈ G')) : G1 p G → G1 p G' := by
  rintro ⟨O, cr, ph, ψ, cψ, ψ1, ir⟩
  refine ⟨O, cr, ph, ψ, cψ, ψ1, fun W a b d => ir W a b fun k ⟨⟨c, m, e⟩, f⟩ => d k ⟨⟨c, ?_, e⟩, f⟩⟩
  obtain ⟨s, rfl, w⟩ := h c m
  refine w fun l o y => ?_
  have := O.quotient_finite_of_isOpen cr.1
  obtain ⟨r, r0, -, t⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y
  have := congrArg Multiplicative.toAdd (f (l.comp O.subtype) (o.comp continuous_subtype_val) ⟨_, t⟩)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, e, Subgroup.subtype_apply, map_pow s, map_pow l, map_pow l, toAdd_pow, toAdd_pow] at this
  exact Multiplicative.toAdd.injective (nsmul_right_injective r0.ne' this)
variable (Y : ClosedProPSurfaceGroup p)
theorem tendsto_pow_prime_pow_of_trivial_mod_frattini (c : (meM Y.Q)ˣ) (h : ∀ f : Y.Q →* Multiplicative (ZMod p), Continuous f → ∀ y, f (meK c y) = f y) (x : Y.Q) : Tendsto (fun n : ℕ => meK (c ^ p ^ n) x) atTop (𝓝 x) := by
  have : Pf Y.Q := {}
  intro O hO
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  let C : OpenNormalSubgroup Y.Q := ⟨⟨⨅ u : (meM Y.Q)ˣ, V.toSubgroup.comap (meF u.1), Subgroup.isOpen_of_mem_nhds _ (g := 1)
    ((endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf _ (V.isOpen.mem_nhds V.one_mem)).mono fun y m => Subgroup.mem_iInf.2 fun u => m _ (continuous_endomorphism_apply _))⟩, Subgroup.normal_iInf_normal fun _ => inferInstance⟩
  have us : ∀ u : (meM Y.Q)ˣ, ∀ q ∈ C.toSubgroup, meK u q ∈ C.toSubgroup := fun u q m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m (t * u)
  have := finite_quotient_openNormalSubgroup C
  have := C.isNormal'
  have m : C.toSubgroup.map (meK c).toMonoidHom = C.toSubgroup := le_antisymm (by rintro _ ⟨q, a, rfl⟩; exact us c q a) fun q a => ⟨_, us c⁻¹ q a, endomorphism_unit_apply_inv_apply c q⟩
  let α : MulAut (Y.Q ⧸ C.toSubgroup) := QuotientGroup.congr _ _ (meK c) m
  obtain ⟨a, ha⟩ := MarkedExtensions₂.hall_exists_pow_prime_pow_eq_one_of_isPGroup (isPGroup_quotient_of_Pp Y.pro C) α fun t q => by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    exact h (t.comp (QuotientGroup.mk' _)) ((isLocallyConstant_quotient_mk_openNormalSubgroup C).comp t).continuous q
  have pw : ∀ (m : ℕ) (q : Y.Q), (α ^ m) q = (meK (c ^ m) q :) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact fun q => by rw [pow_succ, pow_succ, map_mul]; exact ih _
  refine mem_map.2 ((eventually_ge_atTop a).mono fun n l => hV _ (QuotientGroup.eq.2 ?_))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  have := pw (p ^ (a + d)) x
  rw [pow_add p, pow_mul α, ha, one_pow, ← pow_add] at this
  exact Subgroup.mem_iInf.1 (QuotientGroup.eq.1 this) 1
theorem exists_aut_group_tendsto_pow_prime_pow : ∃ (A : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A) (_ : CompactSpace A) (K : A →* MulAut Y.Q), Function.Injective K ∧
    (∀ c : MulAut Y.Q, Continuous c → ∃ u, K u = c) ∧ (Continuous fun z : A × Y.Q => K z.1 z.2) ∧
    ∀ c, (∀ f : Y.Q →* Multiplicative (ZMod p), Continuous f → ∀ y, f (K c y) = f y) → ∀ x, Tendsto (fun n : ℕ => K (c ^ p ^ n) x) atTop (𝓝 x) := by
  have he := endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have c1 : Continuous fun z : (meM Y.Q)ˣ × Y.Q => meF z.1.1 z.2 := (continuous_meF_uncurry_of_equicontinuous he).comp (f := fun z : (meM Y.Q)ˣ × Y.Q => (z.1.1, z.2)) (by fun_prop)
  exact ⟨(meM Y.Q)ˣ, inferInstance, inferInstance, inferInstance, inferInstance, meK, injective_units_to_mulAut, fun c h => ⟨unitOfContinuousMulAut c h (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv) h), rfl⟩, c1, tendsto_pow_prime_pow_of_trivial_mod_frattini Y⟩
theorem exists_aut_outer_multiplier_open_proP (dt : LargeEigenvaluesLargeMultiplier) : ∃ (A B : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : Pf A) (_ : Group B) (_ : TopologicalSpace B) (_ : Pf B) (K : A →* MulAut Y.Q) (J : Y.Q →* A) (ν : A →ₜ* B)
    (η : A →* ℤ_[p]ˣ) (U : Subgroup A), Function.Injective K ∧ (∀ c : MulAut Y.Q, Continuous c → ∃ u, K u = c) ∧ (∀ q, K (J q) = MulAut.conj q) ∧ Continuous J ∧
    (Continuous fun z : A × Y.Q => K z.1 z.2) ∧ Function.Surjective ν ∧ ν.toMonoidHom.ker = J.range ∧ Continuous η ∧ (∀ u v, MapActsOnSecondHomologyBy p Y.a Y.b (K u) v ↔ η u = v) ∧ IsOpen (U : Set A) ∧
    (∀ u, (∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (K u y) = l y) → u ∈ U) ∧ (∀ u ∈ U, Tendsto (fun n : ℕ => u ^ p ^ n) atTop (𝓝 1)) ∧
    ∀ (E : Type) [TopologicalSpace E] (k : E → A), (∀ x, Continuous fun e => K (k e) x) → Continuous k := by
  have hP : ProP p Y.Q := fun U o _ => Y.pro ⟨U, o⟩
  obtain ⟨A, _, _, _, _, K, ki, lift, c1, lim⟩ := exists_aut_group_tendsto_pow_prime_pow Y
  have c2 : ∀ x, Continuous fun e => K e x := fun x => c1.comp (Continuous.prodMk_left x)
  have c3 : ∀ e, Continuous (K e) := fun e => c1.comp (Continuous.prodMk_right e)
  have em : IsEmbedding fun e : A => (K e : Y.Q → Y.Q) := ((continuous_pi c2).isClosedEmbedding (DFunLike.coe_injective.comp ki)).isEmbedding
  have : TotallyDisconnectedSpace A := ⟨isTotallyDisconnected_of_image em.continuous.continuousOn em.injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : Pf A := {}
  obtain ⟨J, KJ⟩ : ∃ J : Y.Q →* A, ∀ q, K (J q) = MulAut.conj q := by
    choose J h using fun q : Y.Q => lift (MulAut.conj q) (show Continuous fun x => q * x * q⁻¹ by fun_prop)
    exact ⟨.mk' J fun u v => ki (by rw [map_mul, h, h, h, map_mul]), h⟩
  have cJ : Continuous J := em.continuous_iff.2 (continuous_pi fun x => by simp only [Function.comp_apply, KJ, MulAut.conj_apply]; fun_prop)
  obtain ⟨B, _, _, _, ν, n1, n2⟩ := exists_profinite_quotient_ker_eq J.range ⟨by rintro _ ⟨q, rfl⟩ u; exact ⟨K u q, ki (MulEquiv.ext fun x => by simp [KJ])⟩⟩ (isCompact_range cJ).isClosed
  obtain ⟨ι⟩ := MarkedExtensions₂.M.nonempty_Qb_ringEquiv_complex p
  obtain ⟨η, e3⟩ : ∃ η : A →* ℤ_[p]ˣ, ∀ u v, MapActsOnSecondHomologyBy p Y.a Y.b (K u) v ↔ η u = v := by
    choose η e1 e2 using fun u => (dt p Y (K u) ι.toRingHom (c3 u)).1
    refine ⟨.mk' η fun u v => (e2 _ _ fun l m hl hm => ?_).symm, fun u v => ⟨fun h => (e2 u v h).symm, fun h => h ▸ e1 u⟩⟩
    have h1 := e1 v (l.comp (K u)) (m.comp (K u)) (hl.comp (c3 u)) (hm.comp (c3 u))
    have h2 : om p Y.a Y.b (l.comp (K u)) (m.comp (K u)) = _ := e1 u l m hl hm
    rw [h2, ← mul_assoc, mul_comm (η v).1] at h1
    rw [map_mul]
    exact h1
  let U : Subgroup A :=
    { carrier := {e | ∀ l : Y.Q →* Multiplicative (ZMod p), Continuous l → ∀ y, l (K e y) = l y}
      one_mem' := fun l _ y => by simp
      mul_mem' := fun a b l o y => by rw [map_mul, MulAut.mul_apply, a l o, b l o]
      inv_mem' := fun {e} a l o y => by rw [← a l o, map_inv, MulAut.apply_inv_self] }
  refine ⟨A, B, _, _, ‹_›, _, _, ‹_›, K, J, ν, η, U, ki, lift, KJ, cJ, c1, n1, n2, ?_, e3, ?_, fun u h f o y => ?_, fun u m => ?_, fun E _ k h => em.continuous_iff.2 (continuous_pi h)⟩
  · obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
    have c0 : Continuous fun e => (η e).1 := by
      refine Continuous.congr (f := fun e => om p (K e ∘ Y.a) (K e ∘ Y.b) l m) ?_ fun e => by simpa only [o, mul_one] using (e3 e _).2 rfl l m cl cm
      simp only [om, Function.comp_apply]
      fun_prop
    exact Units.continuous_iff.2 ⟨c0, (c0.comp continuous_inv).congr fun e => congrArg Units.val (map_inv η e)⟩
  · obtain ⟨V, o, ph⟩ := exists_isOpen_frattini Y.sf
    have op : IsClosed (Prod.fst '' {z : A × Y.Q | (K z.1 z.2)⁻¹ * z.2 ∈ V}ᶜ) := isClosedMap_fst_of_compactSpace _ (o.preimage (c1.inv.mul continuous_snd)).isClosed_compl
    refine U.isOpen_of_mem_nhds (g := 1) (mem_of_superset (op.isOpen_compl.mem_nhds ?_) fun u m f c y => ?_)
    · rintro ⟨⟨_, q⟩, m, rfl⟩
      exact m (by simp)
    · have := ph f c (show (K u y)⁻¹ * y ∈ V from by_contra fun n => m ⟨(u, y), n, rfl⟩)
      rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
  · obtain ⟨L, L1, -, -, -, L5⟩ := padicCharacterCoordinates_holds p Y.Q Y.g Y.a Y.b hP Y.sf
    have := L5 f.ker (isClosed_singleton.preimage o) (fun x y => by simp [mul_comm (f x)]) (K u y / y) (.inl fun i => by rw [map_div, h _ (L1 i).1, div_self', toAdd_one])
    rwa [MonoidHom.mem_ker, map_div, div_eq_one] at this
  · exact em.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun x => by simpa using lim u m x)
theorem isOfFinOrder_and_not_of_isWeightedBase (inf : MultiplierFiniteOnGeometricGroup) {A B : Type} [Group A] [TopologicalSpace A] [Pf A] [Group B] [TopologicalSpace B] [Pf B] {K : A →* MulAut Y.Q} {J : Y.Q →* A} {ν : A →ₜ* B} {η : A →* ℤ_[p]ˣ}
    (KJ : ∀ q, K (J q) = MulAut.conj q) (cJ : Continuous J) (c1 : Continuous fun z : A × Y.Q => K z.1 z.2) (n1 : Function.Surjective ν) (n2 : ν.toMonoidHom.ker = J.range) (cη : Continuous η)
    (e3 : ∀ u v, MapActsOnSecondHomologyBy p Y.a Y.b (K u) v ↔ η u = v) (Γ : Subgroup B) (a : A) (bw : IsWeightedBase p Γ (ν a)) (g1 : G1 p (cs ((Γ.comap ν.toMonoidHom).map K))) :
    (∀ u, ν u ∈ Γ → IsOfFinOrder (η u)) ∧ ¬ IsOfFinOrder (η a) := by
  obtain ⟨B', _, _, _, W, t, ax, z, rfl, le⟩ := bw
  have : Pf (A × B') := {}
  let E : Subgroup (A × B') := (ν.toMonoidHom.comp (.fst _ _)).eqLocus (t.toMonoidHom.comp (.snd _ _))
  have : Pf E := profinite_of_isClosed_subgroup E (isClosed_eq (ν.continuous.comp continuous_fst) (t.continuous.comp continuous_snd))
  let π : E →ₜ* B' := ⟨(MonoidHom.snd _ _).comp E.subtype, continuous_snd.comp continuous_subtype_val⟩
  have nJ : ∀ q, ν (J q) = 1 := fun q => n2.ge ⟨q, rfl⟩
  obtain ⟨i1, i2⟩ := inf p Y E (MarkedExtensions₂.B.pb W π) ((J.prod 1).codRestrict E fun q => (nJ q).trans (map_one t).symm) (K.comp ((MonoidHom.fst _ _).comp E.subtype))
    (MarkedExtensions₂.B.weightDataPullback_holds p B' W Y.odd ax E π z fun b => (n1 (t b)).elim fun u h => ⟨⟨(u, b), h⟩, rfl⟩) ((cJ.prodMk continuous_const).subtype_mk _)
    (SetLike.ext fun e => ⟨fun m => by
      obtain ⟨q, h⟩ := n2.le (show ν e.1.1 = 1 from e.2.trans ((congrArg t m).trans (map_one t)))
      exact ⟨q, Subtype.ext (Prod.ext h m.symm)⟩, by rintro ⟨q, rfl⟩; rfl⟩) KJ (c1.comp (f := fun z : E × Y.Q => (z.1.1.1, z.2)) (by fun_prop))
  have f : ∀ u, ν u ∈ W.G.map t.toMonoidHom → IsOfFinOrder (η u) := fun u ⟨b, m, h⟩ => i1 ⟨(u, b), h.symm⟩ m _ ((e3 u _).2 rfl)
  refine ⟨f, fun o => ?_⟩
  obtain ⟨e, v, h, n⟩ := i2 (irreducible_layer_of_homologically_trivial_mem (by
    rintro _ ⟨_, ⟨u, ⟨b, m, h⟩, rfl⟩, rfl⟩
    exact ⟨_, rfl, fun _ => ⟨_, ⟨⟨(u, b), h.symm⟩, m, rfl⟩, rfl⟩⟩) g1)
  obtain rfl := (e3 e.1.1 v).1 h
  let T : Subgroup A := (CommGroup.torsion _).comap η
  have cT : IsClosed (T : Set A) := by
    convert isClosed_eq (cη.pow (p - 1)) (continuous_const (y := 1)) using 1
    exact Set.ext fun u => torsion_padicUnits_isOfFinOrder_iff_pow_pred_eq_one Y.odd _
  obtain ⟨u, m, h⟩ := Subgroup.topologicalClosure_minimal _ (t := T.map ν.toMonoidHom) (sup_le (fun b m => (n1 b).imp fun u (h : ν u = b) => ⟨f u (h ▸ m), h⟩) (Subgroup.zpowers_le.2 ⟨a, o, rfl⟩))
    (cT.isCompact.image ν.continuous).isClosed (le ⟨e.1.2, rfl⟩)
  have : u⁻¹ * e.1.1 ∈ T := f _ (by rw [map_mul, map_inv, show ν u = ν e.1.1 from h.trans e.2.symm, inv_mul_cancel]; exact one_mem _)
  exact n (show e.1.1 ∈ T by simpa using T.mul_mem m this)
end
end ProPGrothendieck.IR.SingleIrreducibleLayer
