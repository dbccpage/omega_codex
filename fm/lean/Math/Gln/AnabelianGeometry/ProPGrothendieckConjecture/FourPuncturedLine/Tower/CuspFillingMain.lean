import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.RestrictionSurjective

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Multiplicative
theorem auxiliaryStatement_holds₂ : DiagonalPointTowerInclusion := by
  rintro p _ Ω Q _ _ _ _ _ _ S T t u P hp hι ⟨-, -, ut, ue, ⟨p1, p2⟩, pv⟩ n al
  classical
  obtain ⟨⟨G, _, _, _, y, h, fr, hc, hs, hk⟩, hi, cj⟩ := exists_tripod_proP_group p n hι
  obtain ⟨R⟩ := rep_ex T
  have g0 : IsFunctionFieldOfGenus Ω Ω⟮u⟯ 0 := ((gn_holds₂ _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _)
    (RatFunc.algEquivOfTranscendental u ut).toRingEquiv (AlgEquiv.commutes _) 0).2 rfl
  obtain ⟨B, -, -, -, hB⟩ := FreeGroupTowers.exists_places_genus_bound_of_largestTower (free_of_rank_three S hp) hι ⟨0, Finset.univ.image P, ue ▸ g0, Finset.univ_nonempty.image _, by simpa using Finset.card_image_le (s := .univ) (f := P),
    fun O d a b => let ⟨c, f⟩ := p2 O d a b; ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), f⟩⟩ R
  have : CharZero R.M := charZero_of_injective_algebraMap (algebraMap Ω R.M).injective
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap Ω T.KK).injective
  obtain ⟨w, rfl⟩ : ∃ w, R.j w = u := R.rng.ge (ue.le (mem_adjoin_simple_self Ω u))
  have wt : Ω⟮w⟯ = ⊤ := map_injective R.j (by rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, R.rng, ← ue])
  have w0 : Transcendental Ω w := fun a => ut (a.algHom R.j)
  have ij : Function.Injective R.ι := R.ι.injective
  have ic : ∀ c, R.ι (algebraMap Ω _ c) = algebraMap Ω _ c := fun c => by rw [← R.j.commutes, R.ovr, ← IsScalarTower.algebraMap_apply]
  have vt : Transcendental Ω (algebraMap _ (AlgebraicClosure R.M) w) := (transcendental_algebraMap_iff (algebraMap R.M (AlgebraicClosure R.M)).injective).2 w0
  have rs := rational_residue_of_isAlgebraic Ω _ (algebraMap _ (AlgebraicClosure R.M) w) (isAlgebraic_intermediateField_of_algebraMap_mem (A := R.M) _ fun z =>
    (adjoin_simple_le_iff (K := IntermediateField.comap (IsScalarTower.toAlgHom Ω R.M (AlgebraicClosure R.M)) Ω⟮algebraMap _ (AlgebraicClosure R.M) w⟯)).2
      (mem_adjoin_simple_self Ω (algebraMap _ (AlgebraicClosure R.M) w)) (wt.ge trivial : z ∈ _))
  choose O o using fun i => rep_ext R.ι (P i).1
  have oe : ∀ i, (P i).1 = (O i).comap R.ι := fun i => ValuationSubring.ext _ _ fun z => (o i z).symm
  have oc : ∀ i c, algebraMap Ω _ c ∈ O i := fun i c => ic c ▸ (o i _).2 ((P i).2.1 c)
  have ot : ∀ i, O i ≠ ⊤ := fun i e => (P i).2.2 (by rw [oe, e]; rfl)
  have ov : ∀ i : Fin 3, (O i.castSucc).valuation (localCoordinatesZeroOneInfinity (algebraMap R.M _ w) i) < 1 := fun i => by
    rw [← R.ovr, ← map_tripodCoordinate, ← valuation_comap_lt_one_iff₁₉, ← oe, ← cu_castSucc_eq_sbc]; exact pv _
  have st : ∀ i d, (∃ a, S.c i a = d) ↔ ∃ γ : ClassGroupPTorsion.GaM R.M, (∀ z, z ∈ O i ↔ γ z ∈ O i) ∧ R.π γ = d := fun i d => by
    rw [← mem_procyclic_iff_mem_range, ← p1]
    refine ⟨fun a => ?_, fun ⟨γ, a, b⟩ z => by rw [← o, ← o, ← b, R.eqv, ← a]⟩
    obtain ⟨γ, rfl⟩ := R.surj d
    obtain ⟨s, b, c⟩ := rep_conj R.π.ker (isClosed_singleton.preimage R.cont) (O i) ((O i).comap (γ : _ →+* _)) fun x e => by
      obtain ⟨z, rfl⟩ := (R.img x).2 e
      rw [o, a z, ← o, R.eqv]; rfl
    exact ⟨γ * s, fun z => (c z).symm, by rw [map_mul, b, mul_one]⟩
  obtain ⟨J, jt, j1, j2, ja⟩ := exists_embedding_congr_algebraMap n vt (O 3) (oc 3) (rs ⟨_, oc 3, ot 3⟩) (by rw [← R.ovr, ← ic, ← map_sub, ← valuation_comap_lt_one_iff₁₉, ← oe]; exact pv 3)
  obtain ⟨r, rc, ro, hr, rl⟩ := restriction_surjective_on_stabilizers mem_subfield_of_mem_rat_adjoin wt vt J jt ja
  have pl : ∀ A : ValuationSubring (AlgebraicClosure R.M), (∀ c, algebraMap Ω _ c ∈ A) → A.comap J ≠ ⊤ → IsPlaceTrivialOnConstants ℚ (A.comap J) := fun A a b =>
    ⟨b, fun x c => show J x ∈ A from ja x c ▸ a x⟩
  have r1 : ∀ A : ValuationSubring (AlgebraicClosure R.M), (∀ c, algebraMap Ω _ c ∈ A) → A ≠ ⊤ → (∀ z, J z ∈ A) → ∀ γ : ClassGroupPTorsion.GaM R.M, (∀ z, z ∈ A ↔ γ z ∈ A) → r γ = 1 := fun A a b c γ d =>
    Subtype.ext (AlgEquiv.ext fun z => by
      have := (mem_iff_map_mem_iff_valuation_sub_lt_one (k := Ω) A γ.toRingEquiv (fun a => γ.commutes (algebraMap Ω _ a)) (rs ⟨A, a, b⟩)).1 d _ (c z)
      change A.valuation (γ _ - _) < 1 at this
      rw [← hr, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀, sub_eq_zero] at this
      exact this.resolve_right (· (c _)))
  have ke : ∀ γ, R.π γ = 1 → h (r γ) = 1 := fun γ e => hk.ge (Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ =>
    (hB γ).1 e (U.comap r) (h1.comap r) (h2.preimage rc) (by rwa [Subgroup.index_comap_of_surjective _ ro]) fun V A δ a ⟨b, c⟩ => by
      have d : ∀ c, algebraMap Ω _ c ∈ A := fun c => b.ge (V.2.1 c)
      by_cases f : A.comap J = ⊤
      · rw [Subgroup.mem_comap, r1 A d (fun e => V.2.2 (by rw [← b, e]; rfl)) (fun z => f.ge trivial) δ c]
        exact one_mem _
      refine h4 _ (pl A d f) (fun g => ?_) _ ((hi _ (pl A d f) _).1 fun z => (c _).trans (iff_of_eq (congrArg (· ∈ A) (hr δ z).symm)))
      obtain ⟨i, g⟩ := (valuation_mul_one_sub_ne_one_iff _).1 g
      rw [valuation_comap_lt_one_iff₁₉, valuation_comap_lt_one_iff₁₉, map_tripodCoordinate, map_tripodCoordinate, AdjoinSimple.algebraMap_gen, jt, ← map_tripodCoordinate, ← valuation_comap_lt_one_iff₁₉, b] at g
      obtain ⟨β, l, m⟩ := (st i.castSucc _).1 ⟨ofAdd 1, rfl⟩
      exact cusp_generator_ne_one₄ S i (m.symm.trans ((hB β).2 fun N _ _ _ q => q V _ β a ⟨(existsUnique_place_tripod_cusp w0 wt i).unique ⟨oc _, by rw [valuation_comap_lt_one_iff₁₉, map_tripodCoordinate]; exact ov i⟩ ⟨V.2.1, g⟩, l⟩)))
  obtain ⟨φ, fc, fe⟩ := CurveSurfaceGroup.as_lift R.π (h.comp r) R.cont R.surj (hc.comp rc) ke
  replace fe : ∀ γ, φ (R.π γ) = h (r γ) := fe
  have fs : Function.Surjective φ := (hs.comp ro).forall.2 fun γ => ⟨_, fe γ⟩
  obtain ⟨S₀, s1, s2⟩ := exists_surfaceGroup_filling_last_cusp S ⟨φ, fc⟩ fs (by
    obtain ⟨β, l, m⟩ := (st 3 _).1 ⟨ofAdd 1, rfl⟩
    exact m ▸ (fe β).trans (by rw [r1 _ (oc 3) (ot 3) j2 β l, map_one])) y fr
  replace s2 : ∀ i a, φ (S.c i.castSucc a) = S₀.c i a := s2
  have nt : h.ker.map (Ge ℚ⟮t⟯).subtype = ThricePuncturedProPKernel p t := by rw [hk]; rfl
  have mf : ∀ z, z ∈ fixedField (ThricePuncturedProPKernel p t) ↔ ∀ s, h s = 1 → s.1 z = z := fun z => by
    rw [mem_fixedField_iff, ← nt]
    exact ⟨fun a s b => a _ ⟨s, b, rfl⟩, fun a _ ⟨s, b, c⟩ => c ▸ a s b⟩
  obtain ⟨ε, e⟩ := SurfaceActionLimitTower.C.fin_hom (J.comp (algebraMap (fixedField (ThricePuncturedProPKernel p t)) Ω)) R.ι fun z => (R.img _).2 fun γ a => (hr γ _).symm.trans (congrArg J ((mf _).1 z.2 _ (ke γ a)))
  replace e : ∀ z, R.ι (ε z) = J z.1 := e
  have eq : ∀ (z : fixedField (ThricePuncturedProPKernel p t)) s d (z' : fixedField (ThricePuncturedProPKernel p t)), h s = φ d → z'.1 = s.1 z.1 → ε z' = T.af d (ε z) := fun z s d z' a b => ij (by
    obtain ⟨γ, rfl⟩ := R.surj d
    rw [R.eqv, e, e, ← hr, b, ← (mf _).1 z.2 (s⁻¹ * r γ) (by rw [map_mul, map_inv, a, fe, inv_mul_cancel]), ← AlgEquiv.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel_left,
      (mf _).1 z.2 (s⁻¹ * r γ) (by rw [map_mul, map_inv, a, fe, inv_mul_cancel])])
  refine ⟨G, _, _, ‹_›, S₀, ⟨φ, fc⟩, h, ε, fs, s1, s2, hc, hs, nt, fun z => ⟨fun a => ij (by rw [e, a, jt, R.ovr]), fun a => ij (by rw [e, ja _ a, ic]),
    by rw [oe, valuation_comap_lt_one_iff₁₉, map_sub, e, ic]; exact j1 _, eq z⟩, fun x => ⟨?_, fun ⟨a, b⟩ => ?_⟩, fun i W a b => ?_⟩
  · rintro ⟨z, rfl⟩
    refine ⟨?_, fun d a => (eq z 1 d z (h.map_one.trans a.symm) rfl).symm⟩
    obtain ⟨f, g⟩ := SurfaceActionLimitTower.C.fin_hom (J.comp (algebraMap ℚ⟮t⟯ Ω)) (R.ι.comp (Subfield.closure {R.j w}).subtype)
      (mem_subfield_of_mem_rat_adjoin ((R.ι.comp (Subfield.closure {R.j w}).subtype).fieldRange.comap J) ⟨⟨_, Subfield.subset_closure rfl⟩, (R.ovr w).trans jt.symm⟩)
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮t⟯) z).ringHom_of_comp_eq f ε f.injective (RingHom.ext fun c => ij ((g c).trans (e (algebraMap ℚ⟮t⟯ _ c)).symm))
  · obtain ⟨z, c⟩ := mem_range_of_isAlgebraic₂ R.ι J (fun c => (Subfield.closure_le (t := J.fieldRange.comap R.ι)).2 (Set.singleton_subset_iff.2 ⟨t, jt.trans (R.ovr w).symm⟩) c.2) a
    refine ⟨⟨z, (mf z).2 (ro.forall.2 fun γ d => J.injective ?_)⟩, ij ((e _).trans c)⟩
    rw [hr, c, ← R.eqv, b _ ((fe γ).trans d)]
  have c : ((O i.castSucc).comap J).valuation (localCoordinatesZeroOneInfinity t i) < 1 := by rw [valuation_comap_lt_one_iff₁₉, map_tripodCoordinate, jt]; exact ov i
  have d := ne_top_of_valuation_tripodCoordinate_lt_one (u := t) (fun e => n (e ▸ isAlgebraic_zero)) (fun e => n (e ▸ isAlgebraic_one)) c
  obtain ⟨s, l⟩ := cj i _ W (pl _ (oc _) d) a c (cu_castSucc_eq_sbc (u := t) 0 i ▸ b)
  replace l : ∀ z, s.1 z ∈ W ↔ J z ∈ O i.castSucc := l
  refine ⟨h s, Set.ext fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨x, f, rfl⟩
    obtain ⟨γ, m, q⟩ := rl _ (oc _) d (s⁻¹ * x * s) fun z => by
      rw [← l, ← l, (hi W a x).2 f, ← AlgEquiv.mul_apply s.1, ← Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]; rfl
    obtain ⟨v, k⟩ := (st _ _).2 ⟨γ, q, rfl⟩
    exact ⟨v, by simp only [← s2, k, fe, m, map_mul, map_inv]; group⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨γ, q, k⟩ := (st i.castSucc _).1 ⟨v, rfl⟩
    refine ⟨s * r γ * s⁻¹, (hi W a _).1 (s.1.surjective.forall.2 fun z => ?_), by simp only [← s2, ← k, fe, map_mul, map_inv]⟩
    rw [← AlgEquiv.mul_apply _ s.1, ← Subgroup.coe_mul, inv_mul_cancel_right, l, q, ← hr, ← l]; rfl
end ProPGrothendieck.FourPuncturedLine.G
