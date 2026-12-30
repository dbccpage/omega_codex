import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.BaseChange.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.BaseChange.PadicClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.CurveOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.CofinalOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts
section
variable {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  {M : IntermediateField K Ω} {C : Set (ValuationSubring M)} {h : ProPGrothendieck.Ge M →* Q}
omit [IsAlgClosed K] in
theorem exists_countable_set_determining_hom [CharZero K] (G : GaloisHomCondition p C h) : (∃ 𝒞 : Set (OpenSubgroup Q), 𝒞.Countable ∧ ∀ U, ∃ N ∈ 𝒞, N ≤ U) ∧
    ∃ Z : Set Ω, Z.Countable ∧ (∀ z ∈ Z, ∀ u : ProPGrothendieck.Ge M, u.1 z ∈ Z) ∧ ∀ u v : ProPGrothendieck.Ge M, (∀ z ∈ Z, u.1 z = v.1 z) → h u = h v := by
  have := G.1.2.2.2.1
  have q : IsStableUnramifiedProPQuotient M C p h := ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M C p⟩
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt M q
  obtain ⟨𝒞, c, o, f⟩ := MetabelianQuotients.exists_countable_cofinal_open_subgroups₂ (curveProP_openSubgroups_holds p Q K Ω M C h G.1 q).2.1
  refine ⟨⟨_, c.preimage OpenSubgroup.toSubgroup_injective, fun U => (f U U.isOpen).elim fun N a => ⟨⟨N, o N a.1⟩, a.1, a.2⟩⟩, ?_⟩
  have H : ∀ N ∈ 𝒞, ∃ T : Finset Ω, ∀ u : ProPGrothendieck.Ge M, (∀ z ∈ T, u.1 z = z) → h u ∈ N := fun N a => by
    obtain ⟨W, w, e⟩ := isOpen_induced_iff.1 ((o N a).preimage G.2.1)
    exact ((mem_nhds_one_galois_iff_exists_finset W).1 (w.mem_nhds (e.ge (show (1 : ProPGrothendieck.Ge M) ∈ _ by simp)))).imp fun T b u m => e.le (b u.1 m)
  choose! T hT using H
  have rt : ∀ (z y : Ω), y ∈ (minpoly M z).rootSet Ω ↔ Polynomial.aeval y (minpoly M z) = 0 := fun z y =>
    Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))
  refine ⟨⋃ N ∈ 𝒞, ⋃ z ∈ (T N : Set Ω), (minpoly M z).rootSet Ω, c.biUnion fun N _ => (T N).countable_toSet.biUnion fun z _ => ((minpoly M z).rootSet_finite Ω).countable,
    fun y m u => ?_, fun u v e => by_contra fun n => ?_⟩
  · simp only [Set.mem_iUnion, rt] at m ⊢
    obtain ⟨N, a, z, b, m⟩ := m
    exact ⟨N, a, z, b, by rw [Polynomial.aeval_algHom_apply, m, map_zero]⟩
  · obtain ⟨U, -, a, -, b⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M q {h (v⁻¹ * u)}ᶜ isOpen_compl_singleton fun o => n (by
      rw [Set.mem_singleton_iff, map_mul, map_inv, eq_comm, inv_mul_eq_one] at o; exact o.symm)
    obtain ⟨N, m, l⟩ := f U a
    exact b (l (hT N m (v⁻¹ * u) fun z o => v.1.symm_apply_eq.2 (e z (Set.mem_biUnion m (Set.mem_biUnion o ((rt z z).2 (minpoly.aeval _ _))))))) rfl
variable {X : ClosedCurveField p} {ι : K →+* Qb p} {J : Ω →+* X.Ω} (hJ : ∀ c, J (algebraMap K Ω c) = algebraMap _ _ (ι c)) (d : Algebra.trdeg K Ω = 1) {x : Ω} (hx : Transcendental (Qb p) (J x))
include hJ d hx
omit [IsAlgClosed K] [IsAlgClosed Ω] in
theorem transcendental_map_baseChange {y : Ω} (hy : Transcendental K y) : Transcendental (Qb p) (J y) := fun o => by
  have m : ∀ z ∈ K⟮y⟯, J z ∈ (⊥ : IntermediateField (Qb p) X.Ω) := fun z m => (adjoin_simple_le_iff.2 (AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ o) :
    _ ≤ ((⊥ : IntermediateField (Qb p) X.Ω).toSubfield.comap J).toIntermediateField fun c => mem_bot.2 ⟨_, (hJ c).symm⟩) m
  let f : K⟮y⟯ →+* (⊥ : IntermediateField (Qb p) X.Ω) := (J.comp (algebraMap K⟮y⟯ Ω)).codRestrict _ fun z => m z.1 z.2
  exact hx ((((AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d y hy).isAlgebraic x).ringHom_of_comp_eq f J f.injective rfl).restrictScalars (Qb p))
theorem exists_baseChange_curve_surjective_hom (bc : GroupInvariantUnderConstantChange) (hp : p ≠ 2) (G : GaloisHomCondition p C h) : ∃ (C' : _) (r : ProPGrothendieck.Ge (adjoin (Qb p) (J '' M)) →* ProPGrothendieck.Ge M), GaloisHomCondition p C' (h.comp r) ∧ Function.Surjective r ∧
    (∀ u z, J ((r u).1 z) = u.1 (J z)) ∧ (HasNonconstantProPUnit p M C → HasNonconstantProPUnit p _ C') ∧ (MaxProPUnramifiedKernel M C p ≠ MaxProPUnramifiedKernel M ∅ p → MaxProPUnramifiedKernel _ C' p ≠ MaxProPUnramifiedKernel _ ∅ p) := by
  classical
  have := G.1.2.2.2.1
  generalize e : adjoin (Qb p) (J '' M) = M'
  let j : M →+* M' := (J.comp (algebraMap M Ω)).codRestrict M' fun z => e ▸ subset_adjoin _ _ ⟨z, z.2, rfl⟩
  obtain ⟨y, hy⟩ := (trdeg_ne_zero_iff.1 (by rw [G.1.2.1]; exact one_ne_zero) : Algebra.Transcendental K M).transcendental
  obtain ⟨t1, t2⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim M' (j y).2 (transcendental_map_baseChange hJ d hx fun a => hy (isAlgebraic_iff.2 a))
  have fg : M'.FG := by
    obtain ⟨S, hS⟩ := G.1.1
    refine ⟨S.image J, e ▸ le_antisymm (adjoin.mono _ _ _ (by rw [Finset.coe_image]; exact Set.image_mono (hS ▸ subset_adjoin _ _))) (adjoin_le_iff.2 ?_)⟩
    rintro _ ⟨z, m, rfl⟩
    exact (hS.ge.trans (adjoin_le_iff.2 fun z m => subset_adjoin (Qb p) _ (Finset.mem_image_of_mem J m)) :
      _ ≤ ((adjoin (Qb p) (S.image J : Set X.Ω)).toSubfield.comap J).toIntermediateField fun c => show J _ ∈ adjoin _ _ from hJ c ▸ IntermediateField.algebraMap_mem _ _) m
  have cv : ∀ D : Set (ValuationSubring M'), D.Finite → Cv M' D := fun D f => ⟨fg, t1, eq_bot_of_isAlgClosed_of_isAlgebraic _, t2, f⟩
  obtain ⟨r, -, rs, hr⟩ := AbsoluteGenusZero.exists_continuous_surjective_restriction₂ hJ G.1 (cv ∅ Set.finite_empty) e.symm
  have up : ∀ (R : Type) [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] D (l : ProPGrothendieck.Ge M →* R) D', GaloisHomCondition p D l → D'.Finite →
      (∀ V, IsPlaceTrivialOnConstants (Qb p) V → (V.comap (algebraMap M' _) ∈ D' ↔ V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ D)) → GaloisHomCondition p D' (l.comp r) := fun R _ _ _ _ D l D' a f b => by
    obtain ⟨l', a1, a2⟩ := bc p K Ω R M D l hp ⟨ι⟩ a (Qb p) X.Ω ι J M' D' ⟨.id _⟩ hJ e.symm (cv D' f) b
    rwa [show l.comp r = l' from MonoidHom.ext fun u => (a2 u).elim fun v o =>
      (congrArg l (Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr u z).trans (o.1 z))))).trans o.2]
  let C' := ⋃ A ∈ C, {W : ValuationSubring M' | (∀ a, algebraMap (Qb p) M' a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A}
  have hC : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → (V.comap (algebraMap M' _) ∈ C' ↔ V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ C) := fun V v => by
    refine ⟨fun m => ?_, fun ⟨a, b⟩ => Set.mem_biUnion b ⟨fun a => v.2 _ (isAlgebraic_algebraMap a), rfl, not_forall.1 fun o => a (valuationSubring_eq_top_of_isAlgebraic (V.comap J) o)⟩⟩
    obtain ⟨A, a, -, rfl, z, n⟩ := Set.mem_iUnion₂.1 m
    exact ⟨fun t => n (t.ge (ValuationSubring.mem_top z.1) :), a⟩
  have G' := up Q C h C' G (G.1.2.2.2.2.biUnion fun A _ => by
    rcases Set.eq_empty_or_nonempty {W : ValuationSubring M' | (∀ a, algebraMap (Qb p) M' a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A} with q | ⟨W, a, rfl, z, n⟩
    · rw [q]; exact Set.finite_empty
    refine (NodalFibres.finite_poles_of_nonconstant X.dim fg (j z) fun o => n ?_).subset fun W' ⟨a', b, _⟩ => ⟨a', fun o => n (b ▸ o)⟩
    obtain ⟨c, hc⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ o
    show j z ∈ W
    exact (Subtype.ext hc : algebraMap (Qb p) M' c = j z) ▸ a c) hC
  refine ⟨C', r, G', rs, hr, fun ⟨u, a, b, c⟩ => ⟨J u, transcendental_map_baseChange hJ d hx a, fun s m => (hr s u).symm.trans (congrArg J (b _ (G.2.2.2.le (G'.2.2.2.ge m)))), fun V v n => ?_⟩, fun n o => n ?_⟩
  · have u0 : u ≠ 0 := fun o => a (o ▸ isAlgebraic_zero)
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₁ ((map_ne_zero J).2 u0), ← map_inv₀]
    change u ∈ V.comap J ∧ u⁻¹ ∈ V.comap J
    by_cases t : V.comap J = ⊤
    · rw [t]; exact ⟨trivial, trivial⟩
    have := c (V.comap J) ⟨t, fun z m => (AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ m).elim fun c e => e ▸ show J _ ∈ V from hJ c ▸ v.2 _ (isAlgebraic_algebraMap _)⟩ fun m => n ((hC V v).2 ⟨t, m⟩)
    rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_inv₀, this, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  · have : (MaxProPUnramifiedKernel M ∅ p).Normal := ⟨fun n a g => Subgroup.mem_sInf.2 fun U u => u.1.conj_mem _ (Subgroup.mem_sInf.1 a U u) g⟩
    have : IsClosed (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)) := by
      rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]
      exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.2.1
    have G0 := up _ ∅ (QuotientGroup.mk' (MaxProPUnramifiedKernel M ∅ p)) ∅ ⟨⟨G.1.1, G.1.2.1, G.1.2.2.1, G.1.2.2.2.1, Set.finite_empty⟩, QuotientGroup.continuous_mk, QuotientGroup.mk_surjective,
      QuotientGroup.ker_mk' _⟩ Set.finite_empty fun V _ => by simp
    rw [← G'.2.2.2, ← G0.2.2.2, ← MonoidHom.comap_ker, ← MonoidHom.comap_ker, QuotientGroup.ker_mk', G.2.2.2] at o
    exact Subgroup.comap_injective rs o
end
theorem normalized_graph_base_change_of_lemmas (hQ : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers) (bc : ProPGrothendieck.HyperbolicCurves.GroupInvariantUnderConstantChange) (ubp : ProPGrothendieck.HyperbolicCurves.UB') : ProPGrothendieck.HyperbolicCurves.NBg := by
  intro p _ K Ω Q _ _ _ _ _ _ _ _ _ M C h hp ⟨i⟩ G k P _ _ _ _ _ _ _ _ _ L D g φ N sp G₀ hy cφ na hN ri H
  have : CharZero K := i.charZero
  have := G.1.2.2.2.1
  have d : Algebra.trdeg K Ω = 1 := by rw [← trdeg_add_eq K M, G.1.2.1, trdeg_eq_zero, add_zero]
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (by rw [G.1.2.1]; exact one_ne_zero) : Algebra.Transcendental K M).transcendental
  replace hx : Transcendental K x.1 := fun a => hx (isAlgebraic_iff.2 a)
  obtain ⟨⟨𝒞, c1, c2⟩, Z, z1, z2, z3⟩ := exists_countable_set_determining_hom G
  obtain ⟨-, Z₀, y1, y2, y3⟩ := exists_countable_set_determining_hom G₀
  obtain ⟨T, hT⟩ := G.1.1
  obtain ⟨T₀, hT₀⟩ := G₀.1.1
  choose S hS using H
  obtain ⟨X, ι, J, hJ, tx, R, fR, hR⟩ := exists_embedding_near_one_descends sp i d hx ((z1.union y1).union ((T.countable_toSet.union T₀.countable_toSet).union (c1.biUnion fun U _ => (S U).countable_toSet)))
  obtain ⟨C', r, G', rs, hr, ut, nu⟩ := exists_baseChange_curve_surjective_hom hJ d tx bc hp G
  obtain ⟨D', r₀, G₀', rs₀, hr₀, -⟩ := exists_baseChange_curve_surjective_hom hJ d tx bc hp G₀
  have ca : ∀ {M : IntermediateField K Ω} {M' : IntermediateField (Qb p) X.Ω} {Q : Type} {h : ProPGrothendieck.Ge M → Q} {κ : Q → Q} {r : ProPGrothendieck.Ge M' → ProPGrothendieck.Ge M} {Z T : Set Ω} {s : Ω ≃ₐ[k] Ω} {s' : X.Au},
      Function.Surjective r → (∀ u z, J ((r u).1 z) = u.1 (J z)) → (∀ z ∈ Z, ∀ u : ProPGrothendieck.Ge M, u.1 z ∈ Z) → (∀ u v : ProPGrothendieck.Ge M, (∀ z ∈ Z, u.1 z = v.1 z) → h u = h v) → adjoin K T = M →
      (∀ z ∈ T, s z = z) → (∀ z ∈ Z, J (s z) = s' (J z)) → CarriesHomTo s' (h ∘ r) (κ ∘ h ∘ r) → CarriesHomTo s h (κ ∘ h) := fun {M M' Q h κ r Z T s s'} rs hr z2 z3 e f a b u => by
    obtain ⟨u, rfl⟩ := rs u
    obtain ⟨v', b1, b2⟩ := b u
    obtain ⟨v, hv⟩ := exists_conj_of_mapsTo_intermediateField s.toRingEquiv (e ▸ map_mem_adjoin_of_fix_generators (K := K) (S := T) (f := s.toRingEquiv) (fun c => (AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (k := K)
      ((((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap (A := Ω)).algHom s.toAlgHom).tower_top K)).imp fun _ => Eq.symm) f) (r u)
    refine ⟨v, hv, (congrArg κ (z3 _ _ fun z m => J.injective (s'.injective ?_))).trans b2⟩
    rw [hr, ← b1, ← a z m, ← hr, ← a _ (z2 z m v)]
    exact congrArg J (hv z).symm
  obtain ⟨θ', hθ'⟩ := exists_algEquiv_carrying_over_closure hQ.2.2.2.1 hp G' G₀' (hy.imp (And.imp_right ut) (Or.imp_left (And.imp_right nu))) cφ na hN ri fun U => by
    obtain ⟨W, w, l⟩ := c2 U
    refine ⟨R ∪ J '' (T ∪ T₀ ∪ S W), fR.union (((T.finite_toSet.union T₀.finite_toSet).union (S W).finite_toSet).image _), fun s' m κ κ' a b n o => ?_⟩
    obtain ⟨s, hs⟩ := hR s' (Fx_le_Fx_of_subset Set.subset_union_left m)
    have f : ∀ z ∈ (T ∪ T₀ ∪ S W : Set Ω), s z = z := fun z y => J.injective ((hs z (.inr (y.imp_right fun y => Set.mem_biUnion w y))).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨z, y, rfl⟩)))
    exact (hS W s κ κ' (fun z y => f z (.inr y)) (ca rs₀ hr₀ y2 y3 hT₀ (fun z y => f z (.inl (.inr y))) (fun z y => hs z (.inl (.inr y))) a)
      (ca rs hr z2 z3 hT (fun z y => f z (.inl (.inl y))) (fun z y => hs z (.inl (.inl y))) b) n o).imp fun q y => ⟨l y.1, y.2⟩
  obtain ⟨y, hy⟩ := mem_range_of_fixed_by_automorphisms hJ d X.dim tx (y := θ' (J x)) fun σ τ a b => by
    have a' : ∀ c, τ.symm (algebraMap _ _ c) = algebraMap _ _ (σ.symm c) := fun c => τ.symm_apply_eq.2 (by rw [a, σ.apply_symm_apply])
    have b' : ∀ z, τ.symm (J z) = J z := fun z => τ.symm_apply_eq.2 (b z).symm
    let θ : X.Ω ≃ₐ[Qb p] X.Ω := .ofRingEquiv (f := (τ.symm.trans θ'.toRingEquiv).trans τ) fun c => by
      change τ (θ' (τ.symm _)) = _
      rw [a', θ'.commutes, a, σ.apply_symm_apply]
    have := ubp p (Qb p) X.Ω Q _ C' _ hp ⟨.id _⟩ G' (by obtain ⟨u, v, n⟩ := na; exact ⟨φ u, φ v, by rwa [← map_mul, ← map_mul]⟩) _ _ θ θ' G₀'.1.1 (fun u => ?_) hθ' (J x)
      fun u _ => u.1.commutes ⟨_, subset_adjoin _ (J '' M) ⟨x, x.2, rfl⟩⟩
    · exact (congrArg (fun z => τ (θ' z)) (b' x)).symm.trans this
    obtain ⟨u1, e1⟩ := exists_conj_of_mapsTo_intermediateField τ (map_mem_adjoin_of_fix_generators (S := J '' L) (f := τ) (fun c => ⟨_, a c⟩) fun _ ⟨z, _, e⟩ => e ▸ b z) u
    obtain ⟨v1, e2, e3⟩ := hθ' u1
    obtain ⟨v, e4⟩ := exists_conj_of_mapsTo_intermediateField τ.symm (map_mem_adjoin_of_fix_generators (S := J '' M) (f := τ.symm) (fun c => ⟨_, a' c⟩) fun _ ⟨z, _, e⟩ => e ▸ b' z) v1
    refine ⟨v, fun z => (e1 _).trans (congrArg τ ((e2 _).trans (congrArg θ' (e4 z)))), ?_⟩
    have q1 : r v = r v1 := Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [hr v1, ← b' z, e4, ← hr, b']))
    have q2 : r₀ u1 = r₀ u := Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [hr₀ u, ← b z, e1, ← hr₀, b]))
    exact (congrArg h q1).trans (e3.trans (congrArg (fun w => φ (g w)) q2))
  have ty : Transcendental K y := fun o => tx ((isAlgebraic_algHom_iff θ'.toAlgHom θ'.injective).1
    (show IsAlgebraic _ (θ' _) from hy ▸ o.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm)))
  obtain ⟨s, s1, s2⟩ := exists_ringEquiv_extending_apply_eq d (.refl K) hx ty
  obtain ⟨w, hw⟩ := exists_algEquiv_of_embeddings_agree (AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d _ hx) (J.comp s) ((θ' : X.Ω →+* X.Ω).comp J) (fun c => by
    change θ' (J _) = J (s _)
    rw [s1, hJ, θ'.commutes, ← hJ]; rfl) (hy.symm.trans (congrArg J s2.symm))
  replace hw : ∀ z, J (s (w z)) = θ' (J z) := hw
  refine ⟨.ofRingEquiv (f := w.toRingEquiv.trans s) fun c => (congrArg s (w.commutes (algebraMap K _ c))).trans (s1 c), fun u => ?_⟩
  obtain ⟨u, rfl⟩ := rs₀ u
  obtain ⟨v, e1, e2⟩ := hθ' u
  refine ⟨r v, fun z => J.injective ?_, e2⟩
  change J ((r₀ u).1 (s (w z))) = J (s (w ((r v).1 z)))
  rw [hr₀, hw, hw, hr, e1]
end ProPGrothendieck.HyperbolicCurves
