import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
theorem isOpen_map_subgroup_of_surjective {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [T2Space H]
    (φ : G →* H) (c : Continuous φ) (s : Function.Surjective φ) (U : Subgroup G) (o : IsOpen (U : Set G)) : IsOpen (U.map φ : Set H) := by
  have := U.quotient_finite_of_isOpen o
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (U.map φ).FiniteIndex := ⟨fun e => this.1 (Nat.eq_zero_of_zero_dvd (e ▸ U.index_map_dvd s))⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((U.isClosed_of_isOpen o).isCompact.image c).isClosed
theorem isClosed_stabilizer_valuationSubring {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (V : ValuationSubring E) : IsClosed (MulAction.stabilizer (E ≃ₐ[F] E) V : Set (E ≃ₐ[F] E)) := by
  let _ : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  have : ContinuousSMul (E ≃ₐ[F] E) E := continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
  have e : (MulAction.stabilizer (E ≃ₐ[F] E) V : Set (E ≃ₐ[F] E)) = ⋂ x : E, (fun g => g⁻¹ • x) ⁻¹' {y | y ∈ V ↔ x ∈ V} := by
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, SetLike.ext_iff, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, Set.mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun x => (isClosed_discrete _).preimage (continuous_inv.smul continuous_const)
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω}
theorem isAlgebraic_adjoin_simple_of_transcendental (ht : Transcendental (Qb p) t) : Algebra.IsAlgebraic ℚ_[p]⟮t⟯ X.Ω := by
  have i : AlgebraicIndependent ℚ_[p] ![t] := algebraicIndependent_unique_type_iff.2 fun h => ht (h.tower_top _)
  have d : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p), X.dim, trdeg_eq_zero, zero_add]
  have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [d])).isAlgebraic_field
  rwa [show Set.range ![t] = {t} by simp] at b
theorem PP_singleton_nonempty (ht : Transcendental (Qb p) t) (z : Qb p) : (X.PP t {z}).Nonempty := by
  have n : (t - X.c z)⁻¹ ∉ (integralClosure (Subring.closure X.ConstantField₃) X.Ω).toSubring := fun h => by
    rw [ClosedCurveField.ConstantField₃, ← RingHom.coe_range, Subring.closure_eq] at h
    have a : IsIntegral (Qb p) (t - X.c z)⁻¹ := by
      obtain ⟨q, m, e⟩ := h
      obtain ⟨r, rfl, -, k⟩ := lifts_and_degree_eq_and_monic (f := X.c.rangeRestrict) (map_surjective _ X.c.rangeRestrict_surjective q) m
      exact ⟨r, k, by rw [eval₂_map] at e; exact e⟩
    exact ht (by simpa [c_eq_algebraMap₂] using a.isAlgebraic.inv.add (isAlgebraic_algebraMap z))
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf, not_forall] at n
  obtain ⟨⟨V, h⟩, n⟩ := n
  have v : IsPlaceTrivialOnConstants ℚ_[p] V := Pl_iff_ne_top_and_c_mem.2 ⟨fun e => n (by subst e; trivial), fun a => h ⟨a, rfl⟩⟩
  exact ⟨V, v, (mem_and_ev_eq_iff_valuation_sub_c_lt_one v).2 (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr n))⟩
theorem exists_smul_eq_of_mem_PP_singleton (ht : Transcendental (Qb p) t) {z : Qb p} {V W : X.ValuationRings} (a : V ∈ X.PP t {z}) (b : W ∈ X.PP t {z}) : ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = W := by
  have := isGalois_adjoin_transcendental ht
  obtain ⟨g, h⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := (Qb p)⟮t⟯) V W (SetLike.ext fun f => ⟨fun m => (value_eq_of_mem_placesOver ht f.2 a b m).1, fun m => (value_eq_of_mem_placesOver ht f.2 b a m).1⟩)
  obtain ⟨s, m, e⟩ := exists_mem_pointwiseFixer_eq_algEquiv g
  exact ⟨s, m, smul_valuationSubring_eq_iff₂.2 fun f => e f ▸ h f⟩
theorem eventually_cofinite_mem_of_mem_PP (ht : Transcendental (Qb p) t) (f : X.Ω) : ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, f ∈ V := by
  have := isAlgebraic_adjoin_transcendental ht
  obtain ⟨q, m, e⟩ : IsIntegral (Qb p)⟮t⟯ f := Algebra.IsIntegral.isIntegral f
  have k : ∀ g : (Qb p)⟮t⟯, ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, g.1 ∈ V := fun g => by
    obtain ⟨r, -, k⟩ := exists_ratFunc_value_eq ht g.2
    refine (finite_setOfPred_isRoot r.denom_ne_zero).eventually_cofinite_notMem.mono fun z n V v => (k V v.1 v.2.1).1.2 ?_
    rwa [show X.ev V t = z from v.2.2]
  filter_upwards [(eventually_all_finset q.support).2 fun i _ => k (q.coeff i)] with z h V v
  obtain ⟨r, a, -, b⟩ := lifts_and_degree_eq_and_monic (f := algebraMap V X.Ω) ((lifts_iff_coeff_lifts _).2 fun i => by
    rw [coeff_map]
    by_cases o : i ∈ q.support
    · exact ⟨⟨_, h i o V v⟩, rfl⟩
    · exact ⟨0, by simp [notMem_support_iff.1 o]⟩) (m.map (algebraMap _ X.Ω))
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (x := f)).1 ⟨r, b, by rwa [eval₂_eq_eval_map, a, ← eval₂_eq_eval_map]⟩
  exact y.2
theorem exists_apply_eq_self_and_res_eq (ht : Transcendental (Qb p) t) (σ : padicAbsGaloisGroup p) : ∃ s : X.Au, s t = t ∧ X.res s = σ := by
  have i : AlgebraicIndependent (Qb p) ![t] := algebraicIndependent_unique_type_iff.2 ht
  have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [X.dim])).isAlgebraic
  rw [show Set.range ![t] = {t} by simp] at b
  have : IsAlgClosure (Algebra.adjoin (Qb p) {t}) X.Ω := ⟨inferInstance, b⟩
  let e := Polynomial.algEquivOfTranscendental (Qb p) t ht
  let g := IsAlgClosure.equivOfEquiv X.Ω X.Ω (e.symm.toRingEquiv.trans ((mapEquiv σ.toRingEquiv).trans e.toRingEquiv))
  have h : ∀ q, g (aeval t q) = aeval t (q.map σ.toRingEquiv.toRingHom) := fun q => by
    have u : ∀ q, aeval t q = algebraMap _ X.Ω (e q) := fun q => by simp [e]
    rw [u, u, IsAlgClosure.equivOfEquiv_algebraMap]; simp
  have c : ∀ a, g (X.c a) = X.c (σ a) := fun a => by simpa [c_eq_algebraMap₂] using h (C a)
  refine ⟨{ g with commutes' := fun a => ?_ }, by simpa using h Polynomial.X, AlgEquiv.ext fun a => X.c.injective ((c_res_eq_apply_c _ a).trans (c a))⟩
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω]
  exact (c _).trans (by rw [σ.commutes]; rfl)
theorem exists_openSubgroup_res_lift_stabilizer {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {S : Set X.Ω} (hS : S.Finite) : ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ ∈ U, ∃ s ∈ X.PointwiseFixingSubgroup S, s • V = V ∧ X.res s = σ := by
  obtain ⟨f, n⟩ : ∃ f, f ∉ V := not_forall.1 fun h => v.1 (eq_top_iff.2 fun f _ => h f)
  obtain ⟨t, ht, m⟩ : ∃ t, Transcendental (Qb p) t ∧ V ∈ X.PP t {0} := ⟨f⁻¹, fun a => n ((Pl_Qb_iff_Pl_padic.2 v).2 f (IsAlgebraic.inv_iff.1 a)), v, inv_mem_and_ev_inv_eq_zero_of_notMem v n⟩
  have := isAlgebraic_adjoin_simple_of_transcendental ht
  have : CharZero ℚ_[p]⟮t⟯ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  have := isGalois_of_isAlgClosed_charZero ℚ_[p]⟮t⟯ X.Ω
  let i : (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) →* X.Au := (X.PointwiseFixingSubgroup _).subtype.comp (galEquivFixingSubgroup ℚ_[p]⟮t⟯).toMonoidHom
  have o : ∀ T : Set X.Ω, T.Finite → IsOpen ((X.PointwiseFixingSubgroup T).comap i : Set (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω)) := fun T h => by
    convert isOpen_setOf_fixes_of_finite (F := ℚ_[p]⟮t⟯) h using 1
    exact Set.ext fun s => mem_Fx_iff_forall_apply_eq (s := i s)
  have c : Continuous (X.res.comp i) := continuous_of_continuousAt_one _ fun U h => by
    rw [map_one, krullTopology_mem_nhds_one_iff] at h
    obtain ⟨E, d, h⟩ := h
    obtain ⟨T, rfl⟩ := E.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
    refine Filter.mem_map.2 <| mem_of_superset ((o _ (T.finite_toSet.image X.c)).mem_nhds (one_mem _)) fun s k => h ((mem_fixingSubgroup_adjoin_iff _ _).2 fun a l => X.c.injective ?_)
    exact (c_res_eq_apply_c _ a).trans (mem_Fx_iff_forall_apply_eq.1 k _ ⟨a, l, rfl⟩)
  let D := MulAction.stabilizer (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) V
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isClosed_stabilizer_valuationSubring V).isCompact
  have e : ∀ g, i g • V = g • V := fun g => rfl
  refine ⟨⟨_, isOpen_map_subgroup_of_surjective ((X.res.comp i).comp D.subtype) (c.comp continuous_subtype_val) (fun σ => ?_) (((X.PointwiseFixingSubgroup S).comap i).comap D.subtype)
    ((o S hS).preimage continuous_subtype_val)⟩, ?_⟩
  · obtain ⟨s, a, rfl⟩ := exists_apply_eq_self_and_res_eq ht σ
    have k := ev_smul_apply_eq_res_ev v s m.2.1
    have l := (apply_mem_smul_valuationSubring_iff (s := s)).2 m.2.1
    rw [a] at k l
    obtain ⟨u, b, r⟩ := exists_smul_eq_of_mem_PP_singleton ht (V := s • V) ⟨Pl_smul_valuationSubring v s, l, by rw [k, show X.ev V t = 0 from m.2.2, map_zero]; rfl⟩ m
    obtain ⟨g, w⟩ := (galEquivFixingSubgroup ℚ_[p]⟮t⟯).surjective ⟨u * s, by
      rw [Fx_adjoin_eq, mem_Fx_singleton_iff, AlgEquiv.mul_apply, a, (mem_Fx_insert_Cs_iff.1 b).1]⟩
    replace w : i g = u * s := congrArg Subtype.val w
    refine ⟨⟨g, (e g).symm.trans (by rw [w, mul_smul, r])⟩, ?_⟩
    change X.res (i g) = _
    rw [w, map_mul, res_eq_one_iff_fixes_Cs.2 (Fx_le_Fx_of_subset (Set.subset_insert _ _) b), one_mul]
  · rintro _ ⟨g, h, rfl⟩
    exact ⟨i g, h, g.2, rfl⟩
theorem ev_holds₂ : PlaceValuesAndConjugacy := fun _ _ _ _ => ⟨fun _ v => ⟨⟨placeValueRingHom v, fun f => ⟨rfl, valuation_sub_placeValue_lt_one v f.2⟩⟩, placeValue_const v, fun s => ⟨Pl_smul_valuationSubring v s, fun _ => ev_smul_apply_eq_res_ev v s⟩, fun _ => exists_openSubgroup_res_lift_stabilizer v⟩,
  fun _ ht => ⟨isAlgebraic_adjoin_simple_of_transcendental ht, fun z => ⟨PP_singleton_nonempty ht z, fun _ a _ => exists_smul_eq_of_mem_PP_singleton ht a⟩, fun f n => ((eventually_cofinite_mem_of_mem_PP ht f).and (eventually_cofinite_mem_of_mem_PP ht f⁻¹)).mono fun _ h V v =>
    ((V.valuation_le_one_iff _).2 (h.1 V v)).eq_of_not_lt fun l => (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 l).elim n (· (h.2 V v))⟩⟩
end ProPGrothendieck.SenTheoryCharts
