import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.FinitelyManyPoles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.BaseChange.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
variable {K Ω Ω' : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
  {F F' : IntermediateField K Ω} {J : Ω →+* Ω'} {M : IntermediateField F Ω'} {D : Set (ValuationSubring M)} {M' : IntermediateField F' Ω'} {D' : Set (ValuationSubring M')}
theorem isGenericPuncture_trdeg_and_transcendental (h : IsGenericPuncture L C F J M D) : Algebra.trdeg Ω Ω' = 1 ∧ ∃ x ∈ L, Transcendental Ω (J x) := by
  obtain ⟨le, -, e, d, _, -⟩ := h
  have := hs_alg le
  refine ⟨by rwa [hs_tr, ← trdeg_add_eq F Ω, trdeg_eq_zero, zero_add] at d, by_contra fun n => ?_⟩
  have : Algebra.IsAlgebraic F M := e ▸ isAlgebraic_adjoin (by
    rintro _ ⟨w, hw, rfl⟩
    exact ((not_not.1 fun h => n ⟨w, hw, h⟩ : IsAlgebraic Ω _).restrictScalars F).isIntegral)
  exact zero_ne_one (trdeg_eq_zero.symm.trans d)
omit [Algebra.IsAlgebraic L Ω] in
theorem comap_valuation_lt_one_iff₁₉ (V : ValuationSubring Ω') (τ : Ω' →+* Ω') (y : Ω') : (V.comap τ).valuation y < 1 ↔ V.valuation (τ y) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀]
  rfl
variable [IsAlgClosed Ω]
theorem isAlgebraic_iff_mem_range_algebraMap (le : L ≤ F) (y : Ω') : IsAlgebraic F y ↔ ∃ c, algebraMap Ω Ω' c = y :=
  have := hs_alg le
  ⟨fun o => AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (o.tower_top Ω), fun ⟨c, e⟩ => e ▸ (Algebra.IsAlgebraic.isAlgebraic (R := F) c).algebraMap⟩
theorem fixes_constants_and_image_of_pu (h : IsGenericPuncture L C F J M D) (u : ProPGrothendieck.Ge M) : (∀ c, u.1 (algebraMap Ω Ω' c) = algebraMap Ω Ω' c) ∧ ∀ f ∈ L, u.1 (J f) = J f :=
  ⟨fun c => (hs_mem _).1 u.2 _ ((isAlgebraic_iff_mem_range_algebraMap h.1 _).2 ⟨c, rfl⟩), fun f m => u.1.commutes ⟨_, h.2.2.1.ge (subset_adjoin _ _ ⟨f, m, rfl⟩)⟩⟩
omit [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω] in
theorem exists_algEquiv_eq_of_fixes_of_pu (h : IsGenericPuncture L C F J M D) (σ : Ω' ≃+* Ω') (a : ∀ c ∈ F, σ (algebraMap Ω Ω' c) = algebraMap Ω Ω' c) (b : ∀ f ∈ L, σ (J f) = J f) : ∃ u : Ω' ≃ₐ[M] Ω', ∀ x, u x = σ x :=
  ⟨.ofRingEquiv (f := σ) fun z => ringHom_eq_on_adjoin (K := F) (S := J '' L) (f := σ) (g := .id _) (fun c => a c c.2) (fun _ ⟨f, m, e⟩ => e ▸ b f m) z.1 (h.2.2.1.le z.2), fun _ => rfl⟩
theorem exists_geometric_eq_of_genericPuncture (h : IsGenericPuncture L C F J M D) (σ : Ω' ≃+* Ω') (a : ∀ c, σ (algebraMap Ω Ω' c) = algebraMap Ω Ω' c) (b : ∀ f ∈ L, σ (J f) = J f) : ∃ u : ProPGrothendieck.Ge M, ∀ x, u.1 x = σ x :=
  let ⟨u, e⟩ := exists_algEquiv_eq_of_fixes_of_pu h σ (fun c _ => a c) b
  ⟨⟨u, (hs_mem _).2 fun x o => ((isAlgebraic_iff_mem_range_algebraMap h.1 x).1 o).elim fun c q => q ▸ (e _).trans (a c)⟩, e⟩
theorem exists_transport_along_lift (h : IsGenericPuncture L C F J M D) (h' : IsGenericPuncture L C F' J M' D') (s : Ω ≃ₐ[L] Ω) (τ : Ω' ≃+* Ω') (a : ∀ c, τ (algebraMap Ω Ω' c) = algebraMap Ω Ω' (s c)) (b : ∀ f ∈ L, τ (J f) = J f) :
    ∃ ρ : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge M', (∀ u x, τ ((ρ u).1 x) = u.1 (τ x)) ∧ ∀ P, ∀ u ∈ NuS M D P, ρ u ∈ NuS M' D' P := by
  classical
  have := h.2.2.2.2.1
  choose r hr using fun u : ProPGrothendieck.Ge M => exists_geometric_eq_of_genericPuncture h' ((τ.trans u.1.toRingEquiv).trans τ.symm) (fun c => τ.symm_apply_eq.2 (show u.1 (τ _) = _ by rw [a, (fixes_constants_and_image_of_pu h u).1]))
    fun f m => τ.symm_apply_eq.2 (show u.1 (τ _) = _ by rw [b f m, (fixes_constants_and_image_of_pu h u).2 f m])
  replace hr : ∀ u x, τ ((r u).1 x) = u.1 (τ x) := fun u x => (congrArg τ (hr u x)).trans (τ.apply_symm_apply _)
  let ρ : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge M' := .mk' r fun u v => Subtype.ext (AlgEquiv.ext fun x => τ.injective (by
    rw [hr]; exact ((hr u _).trans (congrArg u.1 (hr v x))).symm))
  have c : Continuous ρ := continuous_induced_rng.2 (continuous_of_continuousAt_one ((ProPGrothendieck.Ge M').subtype.comp ρ) fun U hU => by
    rw [map_one] at hU
    obtain ⟨B, hB⟩ := hs_fin hU
    rw [Filter.mem_map]
    exact Filter.mem_of_superset (((isOpen_fixing_finset (B.image τ)).preimage continuous_subtype_val).mem_nhds fun _ _ => rfl)
      fun u m => hB _ fun x o => τ.injective ((hr u x).trans (m _ (Finset.mem_image_of_mem _ o))))
  refine ⟨ρ, hr, fun P u => ?_⟩
  rw [klE, klE]
  refine klA ρ c ?_
  rintro u ⟨V, v, n, i⟩
  have v' : ProPGrothendieck.IsPlaceTrivialOnConstants F' (V.comap (τ : Ω' →+* Ω')) := ⟨fun e => v.1 (eq_top_iff.2 fun y _ => τ.apply_symm_apply y ▸ (e.ge trivial : τ.symm y ∈ V.comap (τ : Ω' →+* Ω'))),
    fun y o => ((isAlgebraic_iff_mem_range_algebraMap h'.1 y).1 o).elim fun c q => v.2 _ ((isAlgebraic_iff_mem_range_algebraMap h.1 _).2 ⟨s c, q ▸ (a c).symm⟩)⟩
  have e : ((V.comap (τ : Ω' →+* Ω')).comap J).comap (algebraMap L Ω) = (V.comap J).comap (algebraMap L Ω) :=
    ValuationSubring.ext _ _ fun f => iff_of_eq (congrArg (· ∈ V) (b f f.2))
  refine ⟨_, v', fun o => n ((h.2.2.2.2.2.2 V v).2 (((h'.2.2.2.2.2.2 _ v').1 o).imp (fun q => ⟨fun t => q.1 (valuationSubring_eq_top_of_isAlgebraic (A := L) _ fun z => e.ge (t.ge (ValuationSubring.mem_top z.1) :)), e ▸ q.2⟩)
    fun q f m => ?_)), fun x m => (comap_valuation_lt_one_iff₁₉ _ _ _).2 ?_⟩
  · have := (comap_valuation_lt_one_iff₁₉ _ _ _).1 (q f m)
    rwa [map_sub, RingHom.coe_coe, a, b f m, show s f = f from s.commutes ⟨f, m⟩] at this
  · rw [map_sub, RingHom.coe_coe, show τ ((ρ u).1 x) = _ from hr u x]
    exact i _ m
theorem actsTriviallyOnProGroup_of_genericPuncture (h : IsGenericPuncture L C F J M D) (h' : IsGenericPuncture L C F' J M' D') {P : Set ℕ} {η : Ω' ≃+* Ω'} (a : ActsTriviallyOnProGroup P M D η) : ActsTriviallyOnProGroup P M' D' η := fun u => by
  obtain ⟨ρ, r1, r2⟩ := exists_transport_along_lift h h' 1 (.refl _) (fun _ => rfl) fun _ _ => rfl
  obtain ⟨u', e⟩ := exists_geometric_eq_of_genericPuncture h u.1.toRingEquiv (fixes_constants_and_image_of_pu h' u).1 (fixes_constants_and_image_of_pu h' u).2
  obtain rfl : ρ u' = u := Subtype.ext (AlgEquiv.ext fun x => (r1 u' x).trans (e x))
  obtain ⟨v, w, b, c, d⟩ := a u'
  replace r1 : ∀ u x, (ρ u).1 x = u.1 x := r1
  exact ⟨ρ v, ρ w, by simpa only [r1] using b, by simpa using r2 P _ c, by simpa using r2 P _ d⟩
variable [CharZero K] [IsAlgClosed Ω']
theorem exists_ringEquiv_lift_genericPuncture (hd : Algebra.trdeg K L = 1) (h : IsGenericPuncture L C F J M D) (s : Ω ≃ₐ[L] Ω) :
    ∃ τ : Ω' ≃+* Ω', (∀ c, τ (algebraMap Ω Ω' c) = algebraMap Ω Ω' (s c)) ∧ ∀ z, τ (J z) = J (s z) := by
  let k := algebraicClosure K Ω
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  obtain ⟨d, x, m, hx⟩ := isGenericPuncture_trdeg_and_transcendental h
  have ax := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (k := k) (by rwa [hs_tr, ← trdeg_add_eq K k, trdeg_eq_zero, zero_add] at hd) x fun o =>
    hx (h.2.1 x (o.restrictScalars K) ▸ isAlgebraic_algebraMap x)
  obtain ⟨t, t1, t2⟩ := exists_ringEquiv_extending_apply_eq d s.toRingEquiv hx hx
  obtain ⟨w, hw⟩ := exists_algEquiv_of_embeddings_agree ax ((t : Ω' →+* Ω').comp J) (J.comp (s : Ω →+* Ω)) (fun c => by
    have o := mem_algebraicClosure_iff.1 c.2
    exact (h.2.1 _ (o.algHom (s.restrictScalars K).toAlgHom)).trans ((congrArg t (h.2.1 _ o)).trans (t1 c)).symm) ((congrArg J (s.commutes ⟨x, m⟩)).trans t2.symm)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d (adjoin Ω (J '' k⟮x⟯)) (subset_adjoin _ _ ⟨x, mem_adjoin_simple_self _ _, rfl⟩) hx).2
  obtain ⟨u, e⟩ := AbsoluteGenusZero.exists_algEquiv_extending (algebraMap k Ω) J (fun c => h.2.1 _ (mem_algebraicClosure_iff.1 c.2)) k⟮x⟯ _ rfl x ax hx w
  exact ⟨u.toRingEquiv.trans t, fun c => (congrArg t (u.commutes (algebraMap Ω _ c))).trans (t1 c), fun z => (congrArg t (e z)).symm.trans (hw z)⟩
omit [IsAlgClosed Ω'] in
theorem exists_isGenericPuncture_of_le (fg : L.FG) (fC : C.Finite) (h : IsGenericPuncture L C F' J M' D') (le : L ≤ F) : ∃ M D, IsGenericPuncture L C F J M D := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨d, x, xL, hT⟩ := isGenericPuncture_trdeg_and_transcendental h
  have jc := h.2.1
  obtain ⟨t, ht⟩ := fg
  have jN : ∀ z ∈ L, J z ∈ adjoin Ω ((t.image J : Finset Ω') : Set Ω') := fun z m => by
    rw [← ht] at m
    induction m using adjoin_induction with
    | mem y m => exact subset_adjoin _ _ (Finset.mem_image_of_mem J m)
    | algebraMap c => rw [jc _ (isAlgebraic_algebraMap c)]; exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | inv _ _ a => rw [map_inv₀]; exact inv_mem a
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d Ω⟮J x⟯ (mem_adjoin_simple_self _ _) hT).2
  have : Algebra.IsAlgebraic F Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := L) F fun a => le a.2
  let M := adjoin F ((J : Ω →+* Ω') '' L)
  have jM : ∀ z ∈ L, J z ∈ M := fun z m => subset_adjoin _ _ ⟨z, m, rfl⟩
  have dM : ∀ z ∈ L, J z - algebraMap Ω Ω' z ∈ M := fun z m => sub_mem (jM z m) (M.algebraMap_mem ⟨z, le m⟩)
  obtain ⟨a1, a2⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (F := F) (by rw [← trdeg_add_eq F Ω (A := Ω'), d, trdeg_eq_zero, zero_add]) M (jM x xL) (hT.restrictScalars (algebraMap F Ω).injective)
  have mN : M ≤ (adjoin Ω ((t.image J : Finset Ω') : Set Ω')).restrictScalars F := adjoin_le_iff.2 (by rintro _ ⟨z, m, rfl⟩; exact jN z m)
  have fin := u0_fin (M := M) hT _ (jN x xL) fun z => mN z.2
  let j : L →+* M := ((J : Ω →+* Ω').comp (algebraMap L Ω)).codRestrict M fun z => jM z z.2
  let R : ValuationSubring M → Prop := fun W => ∃ V : ValuationSubring Ω', (∀ c, algebraMap Ω Ω' c ∈ V) ∧ V.comap (algebraMap M Ω') = W
  refine ⟨M, {W | R W ∧ ((W.comap j ≠ ⊤ ∧ W.comap j ∈ C) ∨ ∀ f (m : f ∈ L), J f - algebraMap Ω Ω' f = 0 ∨ (⟨_, dM f m⟩ : M)⁻¹ ∉ W)}, le, jc, rfl, a1, a2, ?_, fun V v => ?_⟩
  · have : ∀ c : ValuationSubring L, ∃ f, c ≠ ⊤ → f ∉ c := fun c => by
      by_contra! o
      exact (o 0).1 (top_unique fun f _ => (o f).2)
    choose f hf using this
    refine ((fC.biUnion fun c _ => fin (j (f c))).union (fin (⟨_, dM x xL⟩ : M)⁻¹)).subset ?_
    rintro W ⟨r, ⟨a, b⟩ | a⟩
    · exact .inl (Set.mem_biUnion b ⟨hf _ a, r⟩)
    · exact .inr ⟨(a x xL).resolve_left fun e => hT (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap x), r⟩
  · refine (and_iff_right ⟨V, fun c => v.2 _ (Algebra.IsAlgebraic.isAlgebraic (R := F) c).algebraMap, rfl⟩).trans (or_congr (and_congr_left' (not_congr ⟨fun e => ?_, fun e => ?_⟩)) (forall₂_congr fun f m => ?_))
    · exact valuationSubring_eq_top_of_isAlgebraic (A := L) _ fun a => e.ge (ValuationSubring.mem_top a)
    · exact top_unique fun a _ => e.ge (ValuationSubring.mem_top a.1)
    · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]; rfl
end ProPGrothendieck.HyperbolicCurves
