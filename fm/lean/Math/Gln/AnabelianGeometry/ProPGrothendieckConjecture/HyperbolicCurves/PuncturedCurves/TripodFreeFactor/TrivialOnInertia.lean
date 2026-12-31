import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.DecompositionGroupSection

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
open ProPGrothendieck.CurveFamilyReduction (Ine)
variable {K Ω Ω' : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)}
  {F : IntermediateField K Ω} {J : Ω →+* Ω'} {M : IntermediateField F Ω'} {D : Set (ValuationSubring M)} {V : ValuationSubring Ω} {x u : Ω} {n : ℕ} {S B : Finset Ω}
variable (C V x u n S B) in
structure djG : Prop where
  aS : ∀ a ∈ S, IsAlgebraic K a
  aB : ∀ a ∈ B, IsAlgebraic K a
  zB : 0 ∈ B
  mx : x ∈ Subfield.closure ((L : Set Ω) ∪ S)
  mu : u ∈ Subfield.closure ((L : Set Ω) ∪ S)
  x0 : x ≠ 0
  xv : V.valuation x < 1
  n0 : n ≠ 0
  xu : V.valuation x = V.valuation u ^ n
  g1 : ∀ V', IsPlaceTrivialOnConstants K V' → V'.valuation x < 1 → (∃ g ∈ ProPGrothendieck.Ge L, ∀ z, g z ∈ V' ↔ z ∈ V) ∧
    ∀ σ : Ω ≃+* Ω, (∀ a, IsAlgebraic K a → σ a = a) → σ u = u → V'.valuation (σ x) < 1 → ∀ f ∈ L, σ f = f
  g2 : ∀ V', IsPlaceTrivialOnConstants K V' → (∀ b ∈ B, V'.valuation (x - b) = 1) → V'.comap (algebraMap L Ω) ∉ C ∧ ∀ σ : Ω ≃+* Ω, (∀ a, IsAlgebraic K a → σ a = a) → σ x = x → Ine σ V' → ∀ f ∈ L, σ f = f
  g3 : ∀ V₁ V₂, IsPlaceTrivialOnConstants K V₁ → IsPlaceTrivialOnConstants K V₂ → ¬ V₁.valuation x < 1 → ¬ V₂.valuation x < 1 → V₁.comap (algebraMap L Ω) ≠ V₂.comap (algebraMap L Ω) →
    ∃ f ∈ Subfield.closure ((L : Set Ω) ∪ {a | IsAlgebraic K a}), (∀ V', IsPlaceTrivialOnConstants K V' → ¬ V'.valuation x < 1 → f ∈ V') ∧ V₁.valuation f < 1 ∧ ¬ V₂.valuation f < 1
  pl : IsPlaceTrivialOnConstants K V
  fg : L.FG
  d : Algebra.trdeg K L = 1
theorem valuation_eq_one_of_isAlgebraic₄ (v : IsPlaceTrivialOnConstants K V) {x : Ω} (a : IsAlgebraic K x) (h : x ≠ 0) : V.valuation x = 1 := valuation_eq_one_of_mem_of_inv_mem h (v.2 _ a) (v.2 _ a.inv)
theorem geometric_fixes_closure_union_algebraic (g : ProPGrothendieck.Ge L) {S : Set Ω} (a : ∀ f ∈ S, IsAlgebraic K f) {x : Ω} (m : x ∈ Subfield.closure ((L : Set Ω) ∪ S)) : g.1 x = x :=
  ringHom_eq_on_closure_union (g.1 : Ω →+* Ω) (.id _) (fun f o => g.1.commutes ⟨f, o⟩) (fun f o => (hs_mem _).1 g.2 f (a f o)) m
theorem djG.tx (G : djG C V x u n S B) : Transcendental K x := fun o => G.x0 (eq_zero_of_isAlgebraic_of_valuation_lt_one G.pl o G.xv)
theorem djG.u0 (G : djG C V x u n S B) : u ≠ 0 := fun o => G.x0 (by simpa [o, G.n0] using G.xu)
theorem djG.tu (G : djG C V x u n S B) : Transcendental K u := fun o => G.xv.ne (by rw [G.xu, valuation_eq_one_of_isAlgebraic₄ G.pl o G.u0, one_pow])
theorem pl_comap_of_ne_top (h : IsGenericPuncture L C F J M D) (v : IsPlaceTrivialOnConstants K V) {W : ValuationSubring Ω'} (a : ∀ z ∈ V, algebraMap Ω Ω' z ∈ W) (b : W.comap J ≠ ⊤) : IsPlaceTrivialOnConstants K (W.comap J) :=
  ⟨b, fun z o => show J z ∈ W from h.2.1 z o ▸ a z (v.2 z o)⟩
variable [Algebra.IsAlgebraic L Ω]
theorem valuation_map_sub_algebraMap_lt_one (h : IsGenericPuncture L C F J M D) {P : ValuationSubring Ω'} (c : ∀ a, algebraMap Ω Ω' a ∈ P) (e : ∀ f ∈ L, P.valuation (J f - algebraMap Ω Ω' f) < 1) {S : Set Ω} (a : ∀ f ∈ S, IsAlgebraic K f)
    {x : Ω} (m : x ∈ Subfield.closure ((L : Set Ω) ∪ S)) : P.valuation (J x - algebraMap Ω Ω' x) < 1 := by
  have t : ∀ z, J z ∈ P := fun z => (valuationSubring_eq_top_of_isAlgebraic (A := L) (P.comap J) fun f => show J f ∈ P by simpa using add_mem (mem_valuationSubring_of_valuation_le_one (e _ f.2).le) (c f)).ge (ValuationSubring.mem_top z)
  have s := IsLocalRing.residue_surjective (R := P)
  generalize IsLocalRing.residue P = ρ at s
  have eq : ∀ z, ρ.comp (J.codRestrict P t) z = ρ.comp ((algebraMap Ω Ω').codRestrict P c) z ↔ P.valuation (J z - algebraMap Ω Ω' z) < 1 := fun z => by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ s]; rfl
  exact (eq x).1 (ringHom_eq_on_closure_union _ _ (fun f o => (eq f).2 (e f o)) (fun f o => (eq f).2 (by simp [h.2.1 f (a f o)])) m)
variable [IsAlgClosed Ω] [CharZero K] [IsAlgClosed Ω'] (h : IsGenericPuncture L C F J M D) (G : djG C V x u n S B) {ε : ProPGrothendieck.Ge M →* (Ω' ≃ₐ[Ω] Ω')} (e : ∀ u z, ε u z = u.1 z)
include h G
include e in
theorem inertiaTrivial_K (U : Subgroup (ProPGrothendieck.Ge M)) (o : IsOpen (U : Set (ProPGrothendieck.Ge M))) (r : ∀ P, IsPlaceTrivialOnConstants F P → P.comap (algebraMap M Ω') ∉ D → ∀ s : ProPGrothendieck.Ge M, Ine s.1 P → s ∈ U) {T} (H : djK T) :
    T Ω Ω' V (J x) x (U.map ε) := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := h.2.2.2.2.1
  have t := transcendental_map_of_pu G.d h G.tx
  obtain ⟨A, hA⟩ := (isOpen_subgroup_iff_exists_finset_fixing U).1 o
  obtain ⟨s, hs⟩ := G.fg
  refine H Ω Ω' V _ x B _ (fun m o => valuation_eq_one_of_isAlgebraic₄ G.pl (isAlgebraic_natCast m) (Nat.cast_ne_zero.2 o)) t (AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (isGenericPuncture_trdeg_and_transcendental h).1 _ t) G.x0 G.xv G.zB
    (fun b m => ⟨G.pl.2 _ (G.aB b m), fun c q l => sub_eq_zero.1 (eq_zero_of_isAlgebraic_of_valuation_lt_one G.pl ((G.aB b m).sub (G.aB c q)) l)⟩) ?_ ⟨A ∪ s.image J, fun γ _ f => ?_⟩ fun P p c b γ f i => ?_
  · rintro _ ⟨g, -, rfl⟩
    exact (e _ _).trans (fixes_map_of_mem_closure_of_pu h g G.aS G.mx)
  · obtain ⟨g, q⟩ := exists_geometric_eq_of_genericPuncture h γ.toRingEquiv γ.commutes fun z m => ringHom_eq_on_adjoin (K := K) (S := s) (f := (γ : Ω' →+* Ω').comp J) (g := J)
      (fun c => show γ (J _) = _ by rw [h.2.1 _ (isAlgebraic_algebraMap c), γ.commutes]) (fun y o => f _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ o))) z (hs.ge m)
    exact ⟨g, hA g fun z m => (q z).trans (f z (Finset.mem_union_left _ m)), AlgEquiv.ext fun z => (e _ _).trans (q z)⟩
  obtain ⟨σ, s1, s2, s3⟩ := exists_ringEquiv_restrict_fixing_algebraic G.d h.2.1 G.tx γ f
  have i' : Ine σ (P.comap J) := fun z m => by rw [u1_cm, map_sub, ← s3]; exact i _ m
  have k := fun o : P.comap J ≠ ⊤ => G.g2 _ (pl_comap_of_ne_top h G.pl (fun z _ => c z) o) fun a m => by
    rw [← SurfaceActionWeightCriterion.valuation_map_eq_one_iff (e := J) (V := P) fun _ => Iff.rfl, map_sub, h.2.1 a (G.aB a m)]; exact b a (.inl m)
  obtain ⟨g, q⟩ := exists_geometric_eq_of_genericPuncture h γ.toRingEquiv γ.commutes fun z m => (s3 z).trans (congrArg J (by
    by_cases o : P.comap J = ⊤
    · exact sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (i' z (o.ge trivial))).resolve_right (· (o.ge trivial)))
    · exact (k o).2 σ s1 s2 i' z m))
  have p' := (pl_iff_ne_top_and_mem_of_pu h).2 ⟨p, c⟩
  refine ⟨g, r P p' (fun m => ((h.2.2.2.2.2.2 P p').1 m).elim (fun o => (k o.1).1 o.2) fun o => (valuation_map_sub_algebraMap_lt_one h c o G.aS G.mx).ne (b x (.inr rfl))) g fun z m => ?_, AlgEquiv.ext fun z => (e _ _).trans (q z)⟩
  rw [q]; exact i z m
theorem eq_one_of_openKernelUnramifiedOutside_of_fixes_two (da : DJa) {T : Ω'} {Y : ValuationSubring Ω' → Prop} {R W : ValuationSubring Ω'}
    (y : (T = J x ∧ ∀ W', Y W' ↔ W'.comap (algebraMap Ω Ω') = V ∧ ¬ W'.valuation (J x) < 1) ∨ (T = J x / algebraMap Ω Ω' x ∧ ∀ W', Y W' ↔ W'.comap (algebraMap Ω Ω') = V ∧ T ∈ W'))
    (g : SurfaceActionWeightCriterion.LiesOverGaussPoint V T R) (w : W < R) (yw : Y W) (H : ∀ P W' : ValuationSubring Ω', (∀ a, algebraMap Ω Ω' a ∈ P) → W' ≤ P → Y W' →
      (∀ f, (∀ s : ProPGrothendieck.Ge M, s.1 f = f) → (∀ W'', Y W'' → f ∈ W'') → (W.valuation f < 1 ↔ W'.valuation f < 1)) →
      ¬ ((P.comap J ≠ ⊤ ∧ (P.comap J).comap (algebraMap L Ω) ∈ C) ∨ ∀ f ∈ Subfield.closure ((L : Set Ω) ∪ S), P.valuation (J f - algebraMap Ω Ω' f) < 1))
    {Q : Type} [Group Q] {t : ProPGrothendieck.Ge M →* Q} (a : openKernelUnramifiedOutside M D t) {s : ProPGrothendieck.Ge M} (k : SurfaceActionWeightCriterion.PreservesValuationSubring₃ s.1 R) (k' : SurfaceActionWeightCriterion.PreservesValuationSubring₃ s.1 W) : t s = 1 := by
  obtain ⟨ε, e⟩ := exists_monoidHom_algEquiv_of_pu h
  obtain ⟨P, W', p, c, l, y', i, j⟩ := inertiaTrivial_K h G e t.ker a.1 a.2 da T Y R W y g w yw
  obtain ⟨_, ⟨v, m, rfl⟩, q⟩ := j (ε s) ((e _ _).trans (fixes_map_of_mem_closure_of_pu h s G.aS G.mx)) (fun z => by rw [e]; exact k z) fun z => by rw [e]; exact k' z
  have p' := (pl_iff_ne_top_and_mem_of_pu h).2 ⟨p, c⟩
  have := a.2 P p' (fun o => H P W' c l y' (fun f b => i f (by rintro _ ⟨g, -, rfl⟩; exact (e _ _).trans (b g)))
    (((h.2.2.2.2.2.2 P p').1 o).imp_right fun o f => valuation_map_sub_algebraMap_lt_one h c o G.aS)) (s * v) fun z o => by rw [← e, map_mul]; exact q z o
  rwa [map_mul, show t v = 1 from m, mul_one] at this
end ProPGrothendieck.HyperbolicCurves
