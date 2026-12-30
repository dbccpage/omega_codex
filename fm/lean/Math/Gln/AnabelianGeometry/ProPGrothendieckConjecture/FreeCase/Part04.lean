import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part03
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace ProPGrothendieck.FreeCase
open Module Filter Function IntermediateField ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.MotivicMarkedExtensions.ProPCurves ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
section
variable {k L L' L'' : Type} [Field k] [Field L] [Algebra k L] [Field L'] [Algebra k L'] [Field L''] [Algebra k L''] {e : L →+* L'} {U : FW.Pic k L' →+ FW.Pic k L}
theorem up_c {e' : L' →+* L''} {e'' U' U''} : Up e U → Up e' U' → Up e'' U'' → e'' = e'.comp e → ∀ x, U'' x = U (U' x) := by
  rintro ⟨r, a, b⟩ ⟨r', a', b'⟩ ⟨r'', a'', b''⟩ rfl
  refine QuotientAddGroup.mk_surjective.forall.2 fun E => ?_
  rw [b', b, b'', ← Finsupp.mapDomain_comp, show r'' = r ∘ r' from funext fun W => Subtype.ext (by rw [a'', comp_apply, a, a']; rfl)]
theorem up_p (h : Up e U) (y x) : FW.Ph e y x ↔ x.1 = U y.1 := let ⟨r, a, b⟩ := h
  ⟨fun ⟨E, r', a', p, q⟩ => by rw [p, q, b, show r = r' from funext fun W => Subtype.ext ((a W).trans (a' W).symm)], fun o => (QuotientAddGroup.mk_surjective y.1).imp fun E p => ⟨r, a, p.symm, by rw [o, ← p, b]⟩⟩
variable (U) in
def tr : FW.To k L' →+ FW.To k L := (U.comp (AddSubgroup.subtype _)).codRestrict _ fun y => U.isOfFinAddOrder y.2
end
variable {p : ℕ} [hp : Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [IsAlgClosed F]
theorem map_div_smul_eq_of_nsmul_eq {V W A : Type} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup W] [Module ℚ_[p] W] [AddCommGroup A] (f : W →+ A) (T : V →ₗ[ℚ_[p]] W) (g : V →+ A) {c d : ℕ} (o : d ≠ 0) (h : ∀ v, c • f (T v) = d • g v) (v) : f (((c : ℚ_[p]) / d) • T v) = g v := by
  have D : (d : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 o
  rw [← smul_inv_smul₀ D v, T.map_smul (d : ℚ_[p]), smul_smul _ (d : ℚ_[p]), div_mul_cancel₀ _ D, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul, h]
section
variable {C X : IntermediateField k F} (cv : Cv C ∅)
include cv
omit cv in
theorem map_mem_of_mem_adjoin {L : Type} [Field L] [Algebra k L] (f : L →ₐ[k] F) {S : Set L} (h : ∀ z ∈ S, f z ∈ X) : ∀ z ∈ adjoin k S, f z ∈ X := (adjoin_le_iff (T := X.comap f)).2 h
theorem correspondenceSpan_f : FW.Fn k C := ⟨fg_top_iff.2 (essFiniteType_iff.2 cv.1), cv.2.1⟩
theorem isAlgebraic_fieldRange_of_trdeg_eq_one {L : Type} [Field L] [Algebra k L] (e : C →ₐ[k] L) (h : Algebra.trdeg k L = 1) : Algebra.IsAlgebraic e.fieldRange L := by
  obtain ⟨t, m, tr⟩ := (dn_r cv).1
  have := isAlgebraic_adjoin_of_trdeg_eq_one h (e ⟨t, m⟩) fun o => tr (isAlgebraic_iff.1 ((isAlgebraic_algHom_iff e e.injective).1 o))
  exact ⟨fun z => (this.1 z).tower_top_of_subalgebra_le (A := k⟮e ⟨t, m⟩⟯.toSubalgebra) (B := e.fieldRange.toSubalgebra) (adjoin_simple_le_iff.2 ⟨_, rfl⟩ : _ ≤ e.fieldRange)⟩
theorem exists_ringAut_extending₂ [Algebra.IsAlgebraic X F] (s : C ≃+* X) : ∃ a : RingAut F, ∀ z : C, a z = s z :=
  have := cv.2.2.2.1
  have : IsAlgClosure C F := ⟨‹_›, ‹_›⟩
  have : IsAlgClosure X F := ⟨‹_›, ‹_›⟩
  ⟨IsAlgClosure.equivOfEquiv F F s, IsAlgClosure.equivOfEquiv_algebraMap F F s⟩
theorem exists_linearMap_moving_classes (cx : Cv X ∅) (a : ConstantPreservingAutomorphisms k F) (h : ∀ z ∈ C, a.1.1 z ∈ X) : ∃ R : PadicH1OfSubfield p C →ₗ[ℚ_[p]] PadicH1OfSubfield p X, ∀ v, CarriesFunctionTo a.1.1 v.1 (R v).1 := by
  choose κ hκ using exists_galois_intertwining_ringAut a.1.1 h
  choose R hR using fun v : PadicH1OfSubfield p C => (ge_mv cv cx a h v (gof_groupMapGerm _)).1
  have e v : (R v).1 = v.1 ∘ κ := funext fun y => hR v _ y (hκ y)
  exact ⟨⟨⟨R, fun v w => Subtype.ext (by simp only [Submodule.coe_add, e]; rfl)⟩, fun c v => Subtype.ext (by simp only [Submodule.coe_smul, e]; rfl)⟩, hR⟩
end
variable {r : ℕ} {C : Fin r → IntermediateField k F} (cv : ∀ i, Cv (C i) ∅) (m : Nonempty (k →+* PadicAlgCl p)) {b : ∀ C : IntermediateField k F, PadicH1OfSubfield p C →+ FW.To k C}
  (k0 : ∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (e : L →ₐ[k] L'), FW.Fn k L → FW.Fn k L' → ∃ U, Up (k := k) e.toRingHom U)
  (k1 : ∀ (C X : IntermediateField k F) (a : F ≃ₐ[k] F) (e : C →ₐ[k] X) U, Cv C ∅ → Cv X ∅ → (∀ z : C, a z = e z) → Up e.toRingHom U → ∃ d ≠ (0 : ℕ), ∀ v v', CarriesFunctionTo a v.1 v'.1 → U (b X v') = d • (b C v).1)
include cv m k0 k1
set_option maxHeartbeats 1600000 in
theorem exists_correspondence_pushforward_transfer {i j X} (cx : Cv X ∅) (l : C i ≤ X) (e : C j →ₐ[k] X) {U} (u : Up e.toRingHom U) {R : PadicH1OfSubfield p (C i) →ₗ[ℚ_[p]] PadicH1OfSubfield p X} (hR : ∀ v, CarriesFunctionTo id v.1 (R v).1) : ∃ N ∈ Submodule.span ℚ_[p] (CorrespondenceEndomorphisms p C), ∀ v, (∀ n ≠ j, N v n = 0) ∧ (b _ (N v j)).1 = U (b X (R (v i))) := by
  classical
  have := (cv j).2.2.2.1
  have : CompactSpace (Ge (C j)) := compactSpace_geometricGroup₂
  have := isAlgebraic_fieldRange_of_trdeg_eq_one (cv j) (X.val.comp e) ((trdeg_eq_of_isAlgebraic_intermediate (C j)).symm.trans (cv j).2.1)
  obtain ⟨α, a⟩ := exists_ringAut_extending₂ (cv j) (X := (X.val.comp e).fieldRange) (AlgEquiv.ofInjectiveField _).toRingEquiv
  obtain ⟨α, a⟩ : ∃ α : F ≃ₐ[k] F, ∀ z : C j, α z = e z := ⟨.ofRingEquiv (f := α) fun c => (a (algebraMap k _ c)).trans ((X.val.comp e).commutes c), a⟩
  obtain ⟨W, w, o, q⟩ := eventually_nhds_iff.1 ((tendsto_groupElement_nhds (C j)).eventually ((tendsto_conj_nhds_constantPreserving (⟨(α.toRingEquiv, 1), α.commutes⟩ : ConstantPreservingAutomorphisms k F)⁻¹).eventually (ge_ev (cv i).1)))
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o q
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Ge (C j) ⧸ N.toSubgroup)
  choose f hf using fun u : N => w _ (n u.2)
  replace hf u z : (f u).1 (α z) = α (u.1.1 z) := (hf ..).symm.trans (congrArg (α <| u.1.1 ·) (α.symm_apply_apply z))
  obtain ⟨B, hB⟩ := exists_end_of_correspondence (p := p) cv ⟨i, j, α, N, f, hf⟩
  obtain ⟨φ, φ1⟩ := Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := ℂ_[p]))
  obtain ⟨T, t1, t2⟩ : ∃ T : End ℚ_[p] (∀ i, PadicH1OfSubfield p (C i)), (∀ v, ∀ n ≠ j, T v n = 0) ∧ ∀ v (u : N), (T v j).1 u = ∑ t : Ge (C j) ⧸ N.toSubgroup, (v i).1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u)) :=
    ⟨.pi fun n => (dn _ φ ∘ₗ .proj n ∘ₗ B.restrictScalars _ ∘ₗ .pi fun i => up _ ∘ₗ .proj i).codRestrict _ fun v => let ⟨_, _, _, _, _, h⟩ := g_dn (cv n) completeCurveMapsFreeValues_holds m; (h _ (hasTopPowerWeightCofinally_of_mem_span _)).2 φ,
      fun v n o => Subtype.ext ((congrArg (dn _ φ) ((hB _).1 n o)).trans (map_zero _)), fun v u => (congrArg φ ((hB _).2 u)).trans (by simp [finsum_eq_sum_of_fintype, up, φ1])⟩
  obtain ⟨s, hs, z⟩ := (mem_nhds_subtype _ _ _).1 (N.isOpen.mem_nhds N.toSubgroup.one_mem)
  obtain ⟨Z, hZ⟩ := exists_finset_fixing_subset_of_mem_nhds hs
  obtain ⟨J, hJ⟩ := cx.1
  let β (t : Ge (C j) ⧸ N.toSubgroup) := (α * t.out.1.restrictScalars k)⁻¹
  obtain ⟨Y, cy, y1, y2, y3⟩ : ∃ Y : IntermediateField k F, Cv Y ∅ ∧ C j ≤ Y ∧ (∀ z ∈ Z, z ∈ Y) ∧ ∀ t, ∀ z ∈ X, β t z ∈ Y := ⟨_, cv_sup_adjoin_finset (cv j) (Z ∪ Finset.univ.biUnion fun t => J.image (β t)), le_sup_left, fun z o => le_sup_right (a := C j) (subset_adjoin _ _ (by simp [o])),
    fun t z o => map_mem_of_mem_adjoin (β t).toAlgHom (fun z o => le_sup_right (a := C j) (subset_adjoin _ _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ o⟩)))) z (hJ.ge o)⟩
  let ε t : X →ₐ[k] Y := ((β t).toAlgHom.comp X.val).codRestrict Y.toSubalgebra fun z => y3 t z z.2
  choose V hV using fun t => k0 _ _ (ε t) (correspondenceSpan_f cx) (correspondenceSpan_f cy)
  choose d d0 d1 using fun t => k1 _ _ (β t) _ _ cx cy (fun _ => rfl) (hV t)
  choose S hS using fun t => exists_linearMap_moving_classes (p := p) cx cy ⟨((β t).toRingEquiv, 1), (β t).commutes⟩ (y3 t)
  obtain ⟨V', hV'⟩ := k0 _ _ (inclusion y1) (correspondenceSpan_f (cv j)) (correspondenceSpan_f cy)
  obtain ⟨c, -, c1⟩ := k1 _ _ 1 _ _ (cv j) cy (fun _ => rfl) hV'
  have key v : c • (b _ (T v j)).1 = (∑ t, d t) • U (b X (R (v i))) := by
    rw [← c1 _ (∑ t, S t (R (v i))) fun x y o => ?_, map_sum, AddSubgroup.val_finsetSum, map_sum, Finset.sum_smul]
    · exact Finset.sum_congr rfl fun t _ => by rw [up_c u (hV t) hV' (RingHom.ext fun z => Subtype.ext ((β t).symm_apply_eq.1 ((congrArg α (t.out.1.commutes z)).trans (a z)))), d1 t _ _ (hS t _), map_nsmul]
    have g : x ∈ N := z (hZ _ fun z q => (o z).symm.trans (y.1.commutes ⟨z, y2 z q⟩))
    rw [t2 v ⟨x, g⟩, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => (exists_galois_intertwining_ringAut (β t).toRingEquiv (y3 t) y).elim fun x' q => (hS t _ x' y q).trans (hR _ _ x' (α.surjective.forall.2 fun z => .trans ?_ (hf _ z).symm))
    exact ((β t).symm_apply_eq.2 (q _)).symm.trans (congrArg (α <| t.out.1 ·) ((o _).trans (congrArg (x.1 <| t.out.1.symm ·) (α.symm_apply_apply z))))
  exact ⟨((c : ℚ_[p]) / (∑ t, d t : ℕ)) • T, Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, j, α, N, f, hf⟩, fun v => ⟨t1 v, fun u => (t2 v u).trans (finsum_eq_sum_of_fintype _).symm⟩⟩), fun v => ⟨fun n o => smul_eq_zero_of_right (_ : ℚ_[p]) (t1 v n o),
    congrArg Subtype.val (map_div_smul_eq_of_nsmul_eq (b _) (.proj j ∘ₗ T) ((tr U).comp ((b X).comp (R ∘ₗ .proj i).toAddMonoidHom)) (fun o => d0 1 (Finset.sum_eq_zero_iff.1 o 1 (Finset.mem_univ _))) (fun v => Subtype.ext (key v)) v)⟩⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 400000 in
attribute [local instance 1000] DivisionSemiring.toSemiring covariant_swap_mul_of_covariant_mul covariant_swap_add_of_covariant_add contravariant_swap_mul_of_contravariant_mul contravariant_swap_add_of_contravariant_add in
attribute [local instance 75] SubmonoidClass.toMulOneClass SubmonoidClass.toMonoid SubmonoidClass.toCommMonoid AddSubmonoidClass.toAddZeroClass AddSubmonoidClass.toAddMonoid AddSubmonoidClass.toAddCommMonoid in
attribute [-instance] IsTopologicalAddTorsor.regularSpace IsTopologicalAddTorsor.t0Space IsTopologicalTorsor.regularSpace IsTopologicalTorsor.t0Space PolynormableSpace.continuousSMul instNontrivialTopologyOfT0SpaceOfNontrivial Ring.HasFiniteQuotients.instFiniteQuotientIdealOfNeZero IsLocalRing.instFiniteQuotientIdealHPowNatMaximalIdealOfIsNoetherianRingOfResidueField instIsMulCommutativeSubtypeMemMinOfIsConcreteLE instIsMulCommutativeSubtypeMemMinOfIsConcreteLE_1 instInfiniteSubtypeMemSubgroupOfIsCyclicOfNontrivial instInfiniteSubtypeMemAddSubgroupOfIsAddCyclicOfNontrivial Matrix.instBorelSpaceOfCountableOfSecondCountableTopology Pi.instCharZero Pi.instExpChar Matrix.instCharZero Matrix.instExpChar Algebra.HasSeparableResidueFieldsAt.isSeparable Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient UniqueFactorizationMonoid.instWfDvdMonoidOfSubsingleton Sigma.isEmpty_fibers CategoryTheory.instIsDiscreteOfSubsingletonOfIsThin CategoryTheory.instLocallySmallOfIsAccessibleCategory in
set_option maxHeartbeats 800000 in
theorem exists_mem_span_correspondenceEndomorphisms {i j} {ψ : FW.To k (C i) →+ FW.To k (C j)} (h : FW.Co ψ) : ∃ N ∈ Submodule.span ℚ_[p] (CorrespondenceEndomorphisms p C), ∀ v, (∀ n ≠ j, N v n = 0) ∧ b _ (N v j) = ψ (b _ (v i)) := by
  classical
  obtain ⟨L, _, _, n, a, c, μ, fL, h⟩ := h
  have := isAlgebraic_fieldRange_of_trdeg_eq_one (cv i) a fL.2
  let : Algebra a.fieldRange F := ((C i).val.comp (AlgEquiv.ofInjectiveField a).symm.toAlgHom).toRingHom.toAlgebra
  let ι : L →ₐ[a.fieldRange] F := IsAlgClosed.lift
  have ι1 (z : C i) : ι (a z) = z := (ι.commutes (AlgEquiv.ofInjectiveField a z)).trans (congrArg Subtype.val ((AlgEquiv.ofInjectiveField a).symm_apply_apply z))
  obtain ⟨J, hJ⟩ := fL.1
  have cx := cv_sup_adjoin_finset (cv i) (J.image ι)
  let ι' : L →ₐ[k] F := ⟨ι, fun x => (congrArg ι (a.commutes x).symm).trans (ι1 _)⟩
  obtain ⟨X, cx, l, ι, ι1⟩ : ∃ X : IntermediateField k F, Cv X ∅ ∧ C i ≤ X ∧ ∃ ι : L →ₐ[k] X, ∀ z : C i, z.1 = ι (a z) := ⟨_, cx, le_sup_left, ι'.codRestrict (toSubalgebra _) fun z =>
    map_mem_of_mem_adjoin ι' (fun z o => le_sup_right (a := C i) (subset_adjoin _ _ (Finset.mem_image_of_mem _ o))) z (hJ.ge trivial), fun z => (ι1 z).symm⟩
  obtain ⟨R, hR⟩ := exists_linearMap_moving_classes (p := p) (cv i) cx 1 l
  obtain ⟨U, u⟩ := k0 _ _ ι fL (correspondenceSpan_f cx)
  obtain ⟨A, a1⟩ := k0 _ _ a (correspondenceSpan_f (cv i)) fL
  obtain ⟨A', a2⟩ := k0 _ _ (ι.comp a) (correspondenceSpan_f (cv i)) (correspondenceSpan_f cx)
  choose G g1 using fun t => k0 _ _ (c t) (correspondenceSpan_f (cv j)) fL
  choose G' g2 using fun t => k0 _ _ (ι.comp (c t)) (correspondenceSpan_f (cv j)) (correspondenceSpan_f cx)
  obtain ⟨d, d0, d1⟩ := k1 _ _ 1 (ι.comp a) _ (cv i) cx ι1 a2
  choose N n1 n2 using fun t => exists_correspondence_pushforward_transfer cv m k0 k1 cx l _ (g2 t) hR
  have y v n : (∑ t, μ t • N t) v n = ∑ t, μ t • N t v n := (congrFun (LinearMap.sum_apply ..) n).trans (Finset.sum_apply ..)
  refine ⟨(((1 : ℕ) : ℚ_[p]) / d) • ∑ t, μ t • N t, Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => zsmul_mem (n1 t) _), fun v => ⟨fun n o => smul_eq_zero_of_right (_ : ℚ_[p]) ((y v n).trans (Finset.sum_eq_zero fun t _ => smul_eq_zero_of_right _ ((n2 t v).1 n o))),
    map_div_smul_eq_of_nsmul_eq (b _) (.proj j ∘ₗ ∑ t, μ t • N t) (ψ.comp ((b _).comp (Pi.evalAddMonoidHom _ i))) d0 (fun v => (one_nsmul _).trans ((congrArg (b _) (y v j)).trans (((map_sum (b _) _ _).trans (Finset.sum_congr rfl fun t _ => map_zsmul (b _) _ _)).trans (.trans ?_ (map_nsmul ψ d _))))) v⟩⟩
  exact (h (tr U (b X (R (v i)))) _ (fun t => b _ (N t v j)) ((up_p a1 ..).2 ((d1 _ _ (hR _)).symm.trans (up_c a1 u a2 rfl _))) fun t => (up_p (g1 t) ..).2 ((n2 t v).2.trans (up_c (g1 t) u (g2 t) rfl _))).symm
omit cv m k0 k1
set_option maxHeartbeats 1600000 in
theorem curveClassComplementsCommutants_of_pushforwards (ku : PushforwardsExistTorsionCompatible) (f1 : FW.F1) (f2 : FW.F2) : CurveClassComplementsCommutants := by
  intro p hp k F _ _ ic _ _ _ r C J A h
  classical
  have := ic.1
  have := ic.2
  have cv := fun i => (h i).1
  have m : Nonempty (k →+* PadicAlgCl p) := ⟨(IsAlgClosed.lift : k →ₐ[ℚ] _).toRingHom⟩
  obtain ⟨k0, b, χ, ku⟩ := ku p k F m
  have sm {w} (v : Fin w → ℚ_[p]) : ∃ n : ℕ, ∀ i, ‖(p ^ n • v) i‖ ≤ 1 := by
    simpa using (eventually_all.2 fun i => ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const (v i)).norm.eventually_le_const (u := 1) (by simp)).exists
  obtain ⟨β, hβ⟩ : ∃ β : ∀ C : IntermediateField k F, PadicH1OfSubfield p C →+ FW.To k C, ∀ C, Cv C ∅ → ∀ v, (β C v).1 = b C v := ⟨fun C => if c : Cv C ∅ then (b C).codRestrict _ (let ⟨_, e, q⟩ := (ku C c).1; e.surjective.forall.2 fun v => (sm v).elim fun n o =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos hp.1.pos n, by rw [← map_nsmul, ← map_nsmul, (q _).2 o]⟩) else 0, fun C c v => congrArg (fun f : PadicH1OfSubfield p C →+ FW.To k C => (f v).1) (dif_pos c)⟩
  choose w e he using fun i => (ku _ (cv i)).1
  let X : FW.Fam k := ⟨r, (C ·), fun i => (J i).subtype _, A, fun i => ⟨lift_injective _ (by
    rw [lift_adjoin, IntermediateField.lift_top]; exact .trans (congrArg _ (Set.ext fun z => ⟨by rintro ⟨z, o, rfl⟩; exact Finset.mem_subtype.1 o, fun o => ⟨⟨z, (h i).2.le (subset_adjoin _ _ o)⟩, Finset.mem_subtype.2 o, rfl⟩⟩)) (h i).2), (cv i).2.1⟩⟩
  obtain ⟨n, E, hE⟩ : ∃ (n : ℕ) (E : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] ∀ i, PadicH1OfSubfield p (C i)), ∀ v, (∀ i, β _ (E v i) = 0) ↔ ∀ i, ‖v i‖ ≤ 1 := ⟨_, (LinearEquiv.funCongrLeft _ _ finSigmaFinEquiv).trans ((LinearEquiv.piCurry _ fun _ _ => _).trans (.piCongrRight e)),
    fun v => (forall_congr' fun i => Subtype.ext_iff.trans ((hβ _ (cv i) _).symm ▸ he i _)).trans (finSigmaFinEquiv.surjective.forall.trans Sigma.forall).symm⟩
  let B : (Fin n → ℚ_[p]) →+ X.T := .pi fun i => (β (C i)).comp (LinearMap.proj i ∘ₗ E.toLinearMap).toAddMonoidHom
  have bs : FW.Fam.Bs B := ⟨fun v => funext_iff.trans (hE v), fun x n o => by
    choose v hv using fun i => (ku _ (cv i)).2.1 (x i).1 n (congrArg Subtype.val (congrFun o i))
    exact ⟨E.symm v, funext fun i => Subtype.ext ((hβ _ (cv i) _).trans ((congrArg (b _ <| · i) (E.apply_symm_apply v)).trans (hv i)))⟩⟩
  have cn {M M' : End ℚ_[p] (Fin n → ℚ_[p])} (q : ∀ v, B (M v) = B (M' v)) : M = M' := LinearMap.ext fun v => funext fun i => by_contra fun o => by
    have := (bs.1 _).1 ((map_sub ..).trans (sub_eq_zero.2 (q (((p : ℚ_[p]) * (M v i - M' v i))⁻¹ • v)))) i
    rw [map_smul, map_smul, ← smul_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ (sub_ne_zero.2 o), norm_inv] at this
    exact this.not_gt ((one_lt_inv₀ (by simp [hp.1.pos])).2 Padic.norm_p_lt_one)
  have ov {g : RingAut k} {u : X.T →+ X.T} {M : End ℚ_[p] (∀ i, PadicH1OfSubfield p (C i))} (a : Fin r → ConstantPreservingAutomorphisms k F) (s : ∀ i, RingAut (C i)) (q : ∀ i, (a i).1.2 = g ∧ (∀ z : C i, (a i).1.1 z = s i z) ∧ (∀ x, FW.Ph (s i).symm.toRingHom (x i) (u x i)) ∧ ∀ v, CarriesFunctionTo (a i).1.1 (v i).1 (M v i).1) : FW.Fam.On B B u (χ g • E.symm.conj M) :=
    fun v => funext fun i => (((ku _ (cv i)).2.2 _).1 _ (q i).2.1).elim fun U o => Subtype.ext ((hβ _ (cv i) _).trans (.trans (congrArg _ (by simp [(q i).1, Units.smul_def])) ((o.2 _ _ ((q i).2.2.2 (E v))).trans
      ((congrArg U (hβ _ (cv i) _).symm).trans ((up_p o.1 ..).1 ((q i).2.2.1 (B v))).symm))))
  have g1 g u (o : X.Ga g u) : ∃ M ∈ ModelGaloisEndomorphisms p C J A, ∀ u' M', X.Ga g u' → FW.Fam.On B B u' M' → M' = χ g • E.symm.conj M := by
    choose s s1 s2 _ using o.2
    choose a ha using fun i => have := (cv i).2.2.2.1; exists_ringAut_extending₂ (cv i) (s i)
    let a' i : ConstantPreservingAutomorphisms k F := ⟨(a i, g), fun c => (ha i (algebraMap k _ c)).trans (congrArg Subtype.val (s1 i c))⟩
    have l i z (q : z ∈ C i) : a i z ∈ C i := ha i ⟨z, q⟩ ▸ Subtype.prop _
    choose R hR using fun i => exists_linearMap_moving_classes (p := p) (cv i) (cv i) (a' i) (l i)
    refine ⟨.pi fun i => R i ∘ₗ .proj i, ⟨g, o.1, fun i => ⟨a' i, rfl, fun z q => (ha i ⟨z, (h i).2.le (subset_adjoin _ _ q)⟩).trans (congrArg Subtype.val (s2 i _ (Finset.mem_subtype.2 q))),
      fun z => ⟨fun q => (a i).injective ((ha i ((s i).symm ⟨_, q⟩)).trans (congrArg Subtype.val ((s i).apply_symm_apply _))) ▸ Subtype.prop _, l i z⟩, fun v => hR i _⟩⟩, fun u' M' o' q => cn fun v => (q v).trans (ov a' s (fun i => ⟨rfl, ha i, ?_, fun v => hR i _⟩) v).symm⟩
    obtain ⟨t, t1, t2, t3⟩ := o'.2 i
    rwa [show s i = t from RingEquiv.ext fun z => (adjoin_le_iff (T := ((s i).toRingHom.eqLocusField t.toRingHom).toIntermediateField fun c => (s1 i c).trans (t1 c).symm)).2 (fun z q => (s2 i z q).trans (t2 z q).symm) ((X.gen i).1.ge trivial)]
  have g2 M (o : M ∈ ModelGaloisEndomorphisms p C J A) : ∃ g u, X.Ga g u ∧ FW.Fam.On B B u (χ g • E.symm.conj M) := by
    obtain ⟨g, o, q⟩ := o
    choose a a1 a2 a3 a4 using q
    let s i : RingAut (C i) := { (a i).1.1.toEquiv.subtypeEquiv fun z => (a3 i z).symm with map_mul' := fun _ _ => Subtype.ext (map_mul (a i).1.1 ..), map_add' := fun _ _ => Subtype.ext (map_add (a i).1.1 ..) }
    choose U hU _ using fun i => ((ku _ (cv i)).2.2 (a i)).1 (s i) fun _ => rfl
    exact ⟨g, .pi fun i => (tr (U i)).comp (Pi.evalAddMonoidHom _ i), ⟨o, fun i => ⟨s i, fun c => Subtype.ext (a1 i ▸ (a i).2 c), fun z q => Subtype.ext (a2 i _ (Finset.mem_subtype.1 q)), fun x => (up_p (hU i) ..).2 rfl⟩⟩,
      ov a s fun i => ⟨a1 i, fun _ => rfl, fun x => (up_p (hU i) ..).2 rfl, a4 i⟩⟩
  refine ⟨fun W q => ?_, fun N q => ?_⟩
  · obtain ⟨W', y, z⟩ := f1 k X X p n n B B bs bs (W.comap E.toLinearMap) (by
      rintro M ⟨g, u, -, o, -, o', -⟩ _ ⟨v, t, rfl⟩
      obtain ⟨M', y, z⟩ := g1 g u o
      simpa [z u _ o o', Units.smul_def] using W.smul_mem (χ g).1 (q _ y ⟨_, t, rfl⟩))
    refine ⟨W'.map E.toLinearMap, fun M o => ?_, by simpa [Submodule.map_comap_eq_of_surjective E.surjective] using (Submodule.orderIsoMapComap E).isCompl z⟩
    rintro _ ⟨_, ⟨v, t, rfl⟩, rfl⟩
    obtain ⟨g, u, a, c⟩ := g2 M o
    exact ⟨_, (W'.smul_mem_iff (χ g).ne_zero).1 (y (_, _) ⟨g, u, u, a, a, c, c⟩ ⟨v, t, rfl⟩), E.apply_symm_apply _⟩
  have := Submodule.mem_map_of_mem (f := E.conj.toLinearMap) (f2 k X X p n n B B bs bs (E.symm.conj N) (by
    rintro M ⟨g, u, u', o, o', t, t'⟩
    obtain ⟨M', y, z⟩ := g1 g u o
    rw [z u _ o t, z u' _ o' t', LinearMap.comp_smul, LinearMap.smul_comp, ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp]
    exact congrArg (χ g • E.symm.conj ·) (q _ y)))
  rw [Submodule.map_span, LinearEquiv.coe_coe, LinearEquiv.conj_conj_symm] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨M, ⟨φ, ⟨ψ, y, z⟩, -, o⟩, rfl⟩
  choose T t1 t2 using fun i j => exists_mem_span_correspondenceEndomorphisms (b := β) cv m k0 (fun C X a e U c c' s t => (((ku C c).2.2 ⟨(a.toRingEquiv, 1), a.commutes⟩).2 X e U c' rfl s t).imp fun d => .imp_right fun q v v' o => by rw [hβ _ c, hβ _ c', q v v' o]) (y i j)
  rw [cn (M := M) (M' := E.symm.conj (∑ i, ∑ j, T i j)) fun v => (o v).trans (funext fun j => (z _ j).trans ?_), LinearEquiv.conj_conj_symm]
  · exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => t1 i j
  refine .trans (Finset.sum_congr rfl fun i _ => (t2 i j (E v)).2.symm) ((map_sum ..).symm.trans (congrArg (β _) ?_))
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply, E.apply_symm_apply, LinearEquiv.symm_symm, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_eq_single j (fun n _ o => (t2 i n _).1 j o.symm) (by simp)).symm
end ProPGrothendieck.FreeCase
