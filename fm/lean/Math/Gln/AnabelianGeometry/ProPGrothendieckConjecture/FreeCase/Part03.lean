import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus

noncomputable section
namespace ProPGrothendieck.FreeCase
open Module Filter Function ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.MotivicMarkedExtensions.ProPCurves ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
variable {p : ℕ} [Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [IsAlgClosed F] {r : ℕ} {C : Fin r → IntermediateField k F} (cv : ∀ i, Cv (C i) ∅)
def TranslatedClassSum {R : Type} [Field R] (x : Fin r × (F ≃ₐ[k] F) →₀ ℚ) (v : ∀ i, Ge (C i) → R) (u : F ≃ₐ[k] F) : R := x.sum fun t q => q * Function.extend (fun y : Ge (C t.1) => y.1.restrictScalars k) (v t.1) (fun _ => 0) (t.2 * u * t.2⁻¹)
theorem eq_of_eqOn_finiteIndex {G : Type} [Group G] [TopologicalSpace G] {S : Set G} (N : Subgroup G) [N.Normal] [N.FiniteIndex] {v w : Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S)} (h : ∀ u ∈ N, v.1 u = w.1 u) : v = w := Subtype.ext (funext fun u => by
  obtain ⟨f, a, -⟩ := exists_monoidHom_openNormal_norm_lt (hasTopPowerWeightCofinally_of_mem_span v)
  obtain ⟨g, b, -⟩ := exists_monoidHom_openNormal_norm_lt (hasTopPowerWeightCofinally_of_mem_span w)
  simpa [a, b, Subgroup.FiniteIndex.index_ne_zero] using h _ (N.pow_index_mem u))
include cv
theorem exists_end_of_correspondence (c : PrimeFreeCorrespondence C) : ∃ B : End ℂ_[p] (CurveHomProduct p C), ∀ v, (∀ i ≠ c.j, B v i = 0) ∧ ∀ u : c.N, (B v c.j).1 u = ∑ᶠ t : Ge (C c.j) ⧸ c.N.toSubgroup, (v c.i).1 (c.f (MulAut.conjNormal (H := c.N.toSubgroup) t.out u)) := by
  classical
  obtain ⟨i, j, a, N, f, h⟩ := c
  have := (cv j).2.2.2.1
  have : CompactSpace (Ge (C j)) := compactSpace_geometricGroup₂
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := N.toSubgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (Ge (C j) ⧸ N.toSubgroup)
  let f' : N.toSubgroup →* Ge (C i) := .mk' f fun x y => Subtype.ext (AlgEquiv.ext (a.surjective.forall.2 fun z => by simp [h]))
  have ex (v : Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) : ∃ w : Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C j) ∅ p : Set (Ge (C j)))), ∀ u : N, w.1 u = ∑ t : Ge (C j) ⧸ N.toSubgroup, v.1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u)) := by
    obtain ⟨g, e, -⟩ := exists_monoidHom_openNormal_norm_lt (hasTopPowerWeightCofinally_of_mem_span v)
    have x (y : N.toSubgroup) := Subtype.val_injective.extend_apply (v.1 ∘ f') 0 y
    obtain ⟨m, m1, m2, m3⟩ := exists_transfer_additive_map N.toSubgroup (N.isOpen.mem_nhds N.one_mem) (φ := Subtype.val.extend (v.1 ∘ f') 0) (fun y b z c => (x (⟨y, b⟩ * ⟨z, c⟩)).trans (by rw [x ⟨y, b⟩, x ⟨z, c⟩]; exact (congrArg v.1 (f'.map_mul ..)).trans ((hasTopPowerWeightCofinally_of_mem_span v).2.1 ..)))
      (by rw [← show _ = nhds (1 : Ge (C j)) from N.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨1, N.one_mem⟩, tendsto_map'_iff]
          exact (((hasTopPowerWeightCofinally_of_mem_span v).1.comp (continuous_galois_of_intertwining (u := fun y : N.toSubgroup => y.1) (u' := f') (cv j) continuous_subtype_val a.toRingEquiv h)).tendsto' _ 0 ((congrArg v.1 f'.map_one).trans (by simp [e]))).congr fun y => (x y).symm)
    replace m3 (u : N) : m u = ∑ t : Ge (C j) ⧸ N.toSubgroup, v.1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u)) := (m3 u u.2).trans ((Equiv.sum_comp (Equiv.inv _) _).symm.trans (Finset.sum_congr rfl fun t _ => by
      obtain ⟨n, o⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup t.out⁻¹
      rw [QuotientGroup.mk_inv, QuotientGroup.out_eq'] at o
      refine .trans (congrArg _ (by simp [o, mul_assoc])) ((x (n⁻¹ * MulAut.conjNormal t.out u * n)).trans (by simp [e, ← show ⇑f' = f from rfl]))))
    obtain ⟨μ, e', -⟩ := exists_monoidHom_openNormal_norm_lt (S := ∅) ⟨m1, m2, by simp⟩
    refine ⟨⟨m, Submodule.subset_span ⟨m1, m2, fun y o => eq_zero_of_forall_norm_lt fun ε q => ?_⟩⟩, m3⟩
    obtain ⟨U, u1, u2, u3, u⟩ := exists_open_normal_subgroup_norm_lt m1 m2 q
    refine (u y).1 (Subgroup.mem_sInf.1 o U ⟨u1, u2, u3, fun V b _ s w => (u s).2 ?_⟩)
    have := (m3 ⟨_, N.toSubgroup.pow_index_mem s⟩).trans (Finset.sum_eq_zero fun t _ => by
      obtain ⟨W, c, d⟩ := exists_place_conj_valuation_sub_lt_one b (⟨(a.toRingEquiv, 1), a.commutes⟩ * geS t.out)⁻¹ _ (valuation_pow_apply_sub_lt_one V s.1.toRingEquiv w N.toSubgroup.index)
      refine (hasTopPowerWeightCofinally_of_mem_span v).2.2 _ (Subgroup.mem_sInf.2 fun U o => o.2.2.2 W c id _ (a.surjective.forall.2 fun z o => ?_))
      convert d _ o using 3
      rw [h, ← show _ = s.1.toRingEquiv ^ _ from map_pow (MulSemiringAction.toRingAut _ F) s.1 _]
      exact congrArg (a <| t.out.1 <| (s.1 ^ _) <| t.out.1.symm ·) (a.symm_apply_apply z).symm)
    rwa [show m s = 0 by simpa [e', Subgroup.FiniteIndex.index_ne_zero] using this, norm_zero]
  choose T hT using ex
  exact ⟨.single _ _ j ∘ₗ ⟨⟨T, fun v w => eq_of_eqOn_finiteIndex N.toSubgroup fun u o => by simp [hT _ ⟨u, o⟩, Finset.sum_add_distrib]⟩, fun c v => eq_of_eqOn_finiteIndex N.toSubgroup fun u o => by simp [hT _ ⟨u, o⟩, Finset.mul_sum]⟩ ∘ₗ .proj i,
    fun v => ⟨fun n o => Pi.single_eq_of_ne o _, fun u => by simp [hT, finsum_eq_sum_of_fintype]⟩⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mem_span_correspondences_of_translatedClassSum {B : End ℂ_[p] (CurveHomProduct p C)} (h : ∀ j, ∃ x, ∀ᶠ u in nhds 1, ∀ v, (B v j).1 u = TranslatedClassSum x (fun i => (v i).1) (u.1.restrictScalars k)) : B ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p C) := by
  classical
  rw [show B = ∑ j, .single _ _ j ∘ₗ .proj j ∘ₗ B from LinearMap.ext fun v => by simp [Finset.univ_sum_single]]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨x, h⟩ := h j
  have := (cv j).2.2.2.1
  have : CompactSpace (Ge (C j)) := compactSpace_geometricGroup₂
  obtain ⟨W, w, o, m⟩ := eventually_nhds_iff.1 (h.and ((eventually_all_finset x.support).2 fun t _ => (tendsto_groupElement_nhds (C j)).eventually ((tendsto_conj_nhds_constantPreserving (⟨(t.2.toRingEquiv, 1), t.2.commutes⟩ : ConstantPreservingAutomorphisms k F)⁻¹).eventually (ge_ev (cv t.1).1))))
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := N.toSubgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (Ge (C j) ⧸ N.toSubgroup)
  choose f hf using fun (t : x.support) (u : N) => (w _ (n u.2)).2 t t.2
  have hf' t u z : (f t u).1 (t.1.2 z) = t.1.2 (u.1.1 z) := (hf ..).symm.trans (congrArg (t.1.2 <| u.1.1 ·) (t.1.2.symm_apply_apply z))
  choose E hE using fun t : x.support => exists_end_of_correspondence (p := p) cv ⟨t.1.1, j, t.1.2, N, f t, hf' t⟩
  refine Set.mem_of_eq_of_mem (y := ∑ t : x.support, (((x t / Fintype.card (Ge (C j) ⧸ N.toSubgroup) : ℚ) : ℂ_[p]) • E t : End ℂ_[p] (CurveHomProduct p C))) (LinearMap.ext fun v => funext fun i => ?_) ?_
  swap
  · exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (⟨_, SubfieldClass.ratCast_mem _ _⟩ : (_ : Subfield ℂ_[p])) (Submodule.subset_span ⟨_, _, _, _, _, hf' t, hE t⟩)
  obtain rfl | q := eq_or_ne i j
  swap
  · simp [q, (hE _ v).1 i q]
  refine eq_of_eqOn_finiteIndex N.toSubgroup fun u m => ?_
  have y (u : N) : (B v i).1 u = ∑ t : x.support, x t * (v t.1.1).1 (f t u) := ((w _ (n u.2)).1 v).trans ((Finset.sum_coe_sort ..).symm.trans (Finset.sum_congr rfl fun t _ => congrArg _ (.trans (congrArg _ (AlgEquiv.ext (g := (f t u).1.restrictScalars k) (hf t u)))
    (Injective.extend_apply (fun _ _ e => Subtype.ext (AlgEquiv.restrictScalars_injective k e)) _ _ (f t u)))))
  have := Finset.sum_congr (s₁ := .univ) rfl fun (t : Ge (C i) ⧸ N.toSubgroup) _ => (span_hasTopPowerWeightCofinally_conj _ t.out u).symm.trans (y (MulAut.conjNormal (H := N.toSubgroup) t.out ⟨u, m⟩))
  rw [Finset.sum_comm] at this
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul, (hE _ v).2 ⟨u, m⟩, finsum_eq_sum_of_fintype, smul_eq_mul, Rat.cast_div, Rat.cast_natCast, div_mul_eq_mul_div, Finset.mul_sum, ← Finset.sum_div, ← this]
  simp
omit cv
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem free_case_of_class_complements_commutants (fq : CurveClassComplementsCommutants) : AbsoluteGenusZero.SemisimpleAndTateProperty p := by
  intro K Ω F Γ _ _ _ _ _ _ _ _ _ _ _ r C π ρ c o ⟨σ, a, h1, h2⟩
  classical
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, .trans ℚ K Ω⟩
  have cv := fun i => (h1 i).1
  choose J hJ using fun i => (cv i).1
  have dn' := fun i => g_dn (p := p) (cv i) completeCurveMapsFreeValues_holds ⟨(IsAlgClosed.lift : Ω →ₐ[ℚ] _).toRingHom⟩
  obtain ⟨W, w, o', m⟩ := eventually_nhds_iff.1 (eventually_all.2 fun i => (eventually_all_finset (insert 0 (J i))).2 fun z m => have m : z ∈ C i := (Finset.mem_insert.1 m).elim (· ▸ zero_mem _) fun m => (hJ i).le (IntermediateField.subset_adjoin _ _ m)
    ((h1 i).2 z m).1.eventually_mem (show (1 : Γ) ∈ _ from ⟨by simp, (a 1 i).injective (by simpa using (((h1 i).2 z m).2 1 1).symm)⟩))
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o' m
  obtain ⟨A, hA⟩ := exists_finset_fixing_subset_of_mem_nhds ((o.isOpenMap_subtype_val _ (have : CompactSpace π.range := isCompact_iff_compactSpace.1 (isCompact_range c); π.rangeRestrict.isOpenMap_of_sigmaCompact π.rangeRestrict_surjective (c.subtype_mk _) _ N.isOpen)).mem_nhds ⟨1, ⟨1, N.one_mem, map_one _⟩, rfl⟩)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨q1, q2⟩ := fq p Ω F r C J (insert (algebraMap K Ω θ) A) fun i => ⟨cv i, hJ i⟩
  let Δ := N.toSubgroup ⊓ (fixingSubgroup _ (A : Set Ω)).comap π
  have : Finite (Γ ⧸ Δ) := Δ.quotient_finite_of_isOpen (Δ.isOpen_of_mem_nhds (g := 1) (((N.isOpen.eventually_mem N.one_mem).and ((eventually_all_finset A).2 fun z _ => ((CurveTowers.e1_gal z).comp_continuous c).eventually_eq 1)).mono fun e q => ⟨q.1, fun z => by simpa using q.2 z z.2⟩))
  have sy e (m : e ∈ N) : IsCurvePermutingAction C (π e) 1 (a e) (ρ e) := (Equiv.ext fun i => (w e (n m) i 0 (by simp)).1 : σ e = 1) ▸ h2 e
  let u : (∀ i, PadicH1OfSubfield p (C i)) →ₗ[ℚ_[p]] CurveHomProduct p C := .pi fun i => up _ ∘ₗ .proj i
  have : ∀ i, FiniteDimensional ℚ_[p] (PadicH1OfSubfield p (C i)) := fun i => let ⟨_, _, x, _, h, _⟩ := dn' i; .of_injective (LinearMap.funLeft _ _ x ∘ₗ Submodule.subtype _) ((injective_iff_map_eq_zero _).2 fun v o => h v (congrFun o))
  let b := finBasis ℚ_[p] (∀ i, PadicH1OfSubfield p (C i))
  have sp : Submodule.span ℂ_[p] (Set.range u) = ⊤ := top_unique fun v _ => Finset.univ_sum_single v ▸ Submodule.sum_mem _ fun i _ => by
    obtain ⟨_, _, x, l, -, h⟩ := dn' i
    rw [show Pi.single i (v i) = ∑ j, (v i).1 (x j) • u (Pi.single i (l j)) from funext fun n => (eq_or_ne n i).elim (by rintro rfl; exact Subtype.ext (by simpa [u, up] using (h _ (hasTopPowerWeightCofinally_of_mem_span _)).1)) fun o => by simp [u, o]]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let S : Set (End ℚ_[p] (∀ i, PadicH1OfSubfield p (C i)) × _) := {M | ∃ e ∈ Δ, ρ e = M.2 ∧ ∀ i v, CarriesFunctionTo (a e i) (v i).1 (M.1 v i).1}
  obtain ⟨s1, s2, s3⟩ := commutant_baseChange_mem_span b (.mk (linearIndependent_of_dual_contraction (b.linearIndependent.map' (.pi fun i => Submodule.subtype _ ∘ₗ .proj i) (LinearMap.ker_eq_bot.2 fun v w e => funext fun i => Subtype.ext (congrFun e i))) (w := u ∘ b) (fun f => .pi fun i => dn _ f ∘ₗ .proj i)
    fun f c i => funext fun j => contraction_smul_base_change ..) (by rw [← Submodule.span_span_of_tower ℚ_[p], Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.coe_range, sp])) (u := u) (Basis.mk_apply _ _) (S := S) (by
      rintro ⟨M, _⟩ ⟨e, m, rfl, h⟩ v
      exact funext fun i => Subtype.ext (funext fun y => (exists_galois_intertwining_ringAut (a e i) (fun z => ((sy e m.1 i).2.1 z).2) y).elim fun x q => ((sy e m.1 i).2.2 _ x y q).trans (congrArg (· • (1 : ℂ_[p])) (h i v x y q).symm)))
  have e1 : Prod.fst '' S = ModelGaloisEndomorphisms p C J (insert (algebraMap K Ω θ) A) := Set.ext fun M => ⟨by
    rintro ⟨⟨M, _⟩, ⟨e, m, -, h⟩, rfl⟩
    exact ⟨π e, Finset.forall_mem_insert .. |>.2 ⟨(π e).commutes θ, fun z o => m.2 ⟨z, o⟩⟩, fun i => ⟨⟨(a e i, π e), (sy e m.1 i).1⟩, rfl, fun z o => (w e (n m.1) i z (by simp [o])).2, (sy e m.1 i).2.1, h i⟩⟩, fun ⟨g, g1, g2⟩ => by
    obtain ⟨g0, g1⟩ := (Finset.forall_mem_insert ..).1 g1
    obtain ⟨_, ⟨e, m, rfl⟩, q⟩ := hA (.ofRingEquiv (f := g) fun z => (IntermediateField.adjoin_le_iff (T := ((g.toRingHom.comp (algebraMap K Ω)).eqLocusField (algebraMap K Ω)).toIntermediateField fun c => by simp)).2 (by rintro _ rfl; exact g0) (hθ.ge trivial)) g1
    refine ⟨(M, ρ e), ⟨e, ⟨m, fun z => (DFunLike.congr_fun q z.1).trans (g1 z z.2)⟩, rfl, fun i v => ?_⟩, rfl⟩
    obtain ⟨a', rfl, a2, a3, a4⟩ := g2 i
    refine (g_mv (cv i) (a := ⟨(a e i, π e), (sy e m i).1⟩) (cv i) (fun z => ((sy e m i).2.1 z).2) _ _).2 ((action_eq_of_eqOn_field (cv i) (fun z o => ?_) ((g_hg (cv i)).2 ⟨_, rfl⟩)).trans ((g_mv (cv i) (cv i) (fun z => (a3 z).2) _ _).1 (a4 v)))
    exact (IntermediateField.adjoin_le_iff (T := ((a e i).toRingHom.eqLocusField a'.1.1.toRingHom).toIntermediateField fun c => ((sy e m i).1 c).trans ((congrArg _ (DFunLike.congr_fun q c)).trans (a'.2 c).symm))).2
      (fun z o => (w e (n m) i z (Finset.mem_insert_of_mem o)).2.trans (a2 z o).symm) ((hJ i).ge o)⟩
  obtain ⟨f, f1⟩ := Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := ℂ_[p]))
  have e2 : Prod.snd '' S = ρ '' Δ := Set.ext fun B => ⟨fun ⟨M, ⟨e, m, q, _⟩, y⟩ => ⟨e, m, q.trans y⟩, fun ⟨e, m, q⟩ => ⟨(.pi fun i => (dn _ f ∘ₗ .proj i ∘ₗ (ρ e).restrictScalars _ ∘ₗ u).codRestrict _ fun v => let ⟨_, _, _, _, _, h⟩ := dn' i; (h _ (hasTopPowerWeightCofinally_of_mem_span _)).2 f, B),
    ⟨e, m, q, fun i v x y t => (congrArg f ((sy e m.1 i).2.2 _ x y t)).trans (show f (_ • 1) = _ by simp [f1])⟩, rfl⟩⟩
  refine ⟨fun U y => (hasStableComplements_of_finite_index ρ Δ (e2 ▸ s1 (e1 ▸ q1)) U (Set.forall_mem_range.2 y)).imp fun _ => .imp_left Set.forall_mem_range.1, fun B y => Submodule.span_le.2 ?_ (s3 B fun M ⟨e, _, q, _⟩ => q ▸ y e)⟩
  rintro B ⟨M, y, z⟩
  choose L hL using s2
  have ext {B B' : End ℂ_[p] (CurveHomProduct p C)} (h : ∀ v, B (u v) = B' (u v)) : B = B' := LinearMap.ext_on_range sp h
  rw [ext fun v => (z v).trans (hL M v).symm]
  refine Submodule.span_induction (p := fun M _ => L M ∈ Submodule.span ℂ_[p] (AbsoluteGenusZero.CurveCorrespondenceOperators p C)) (fun M t => ?_) (by rw [ext (B := L 0) (B' := 0) fun v => by simp [hL]]; exact zero_mem _)
    (fun M M' _ _ s t => by rw [ext (B := L (M + M')) (B' := L M + L M') fun v => by simp [hL]]; exact add_mem s t) (fun c M _ s => by rw [ext (B := L (c • M)) (B' := c • L M) fun v => by simp [hL]]; exact Submodule.smul_of_tower_mem _ c s) (q2 M (e1 ▸ Set.forall_mem_image.2 y))
  obtain ⟨c, t⟩ := t
  obtain ⟨B, hB⟩ := exists_end_of_correspondence (p := p) cv c
  have := (cv c.j).2.2.2.1
  have : CompactSpace (Ge (C c.j)) := compactSpace_geometricGroup₂
  have := c.N.toSubgroup.quotient_finite_of_isOpen c.N.isOpen
  have := c.N.toSubgroup.finiteIndex_of_finite_quotient
  rw [ext (B := L M) (B' := B) fun v => (hL M v).trans (funext fun i => (eq_or_ne i c.j).elim (by rintro rfl; exact eq_of_eqOn_finiteIndex c.N.toSubgroup fun y o => (congrArg (· • (1 : ℂ_[p])) ((t v).2 ⟨y, o⟩)).trans ((finsum_smul' (Set.toFinite _) _).trans ((hB (u v)).2 ⟨y, o⟩).symm))
    fun o => ((congrArg (up _) ((t v).1 i o)).trans (map_zero _)).trans ((hB _).1 i o).symm)]
  exact Submodule.subset_span (s := AbsoluteGenusZero.CurveCorrespondenceOperators p C) ⟨c.i, c.j, c.a, c.N, c.f, c.h, hB⟩
end ProPGrothendieck.FreeCase
