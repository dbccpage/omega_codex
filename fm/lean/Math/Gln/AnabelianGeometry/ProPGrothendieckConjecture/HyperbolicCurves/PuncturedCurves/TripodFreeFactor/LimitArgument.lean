import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.FreeFactor

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} {P : Set ℕ}
theorem exists_conj_mul_inv_mem_nuS_of_sa {τ η : Ω ≃+* Ω} (a : ActsTriviallyOnProGroup P L C τ) (b : ActsTriviallyOnProGroup P L C η) (u : ProPGrothendieck.Ge L) : ∃ v : ProPGrothendieck.Ge L, (∀ x, v.1 (τ (η x)) = τ (η (u.1 x))) ∧ v * u⁻¹ ∈ NuS L C P := by
  obtain ⟨v, _, e, m, -⟩ := b u
  obtain ⟨w, _, f, o, -⟩ := a v
  exact ⟨w, fun x => ((f _).1).trans (congrArg τ (e x).1), by simpa [mul_assoc] using mul_mem o m⟩
variable [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω]
theorem exists_mem_nuS_preserving_valuationSubring (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (s : Ω ≃ₐ[L] Ω) (V : ValuationSubring Ω) (h : ∀ x, (∀ u ∈ NuS L C P, u.1 x = x) → (s x ∈ V ↔ x ∈ V)) :
    ∃ u ∈ NuS L C P, ∀ z, s (u.1 z) ∈ V ↔ z ∈ V := by
  have := hs_gal L
  obtain ⟨g, e⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := fixedField ((NuS L C P).map (ProPGrothendieck.Ge L).subtype)) V (V.comap (s : Ω →+* Ω)) (ValuationSubring.ext _ _ fun z => (h z.1 fun u m => z.2 ⟨u.1, u, m, rfl⟩).symm)
  have k : ∀ z, (∀ u ∈ NuS L C P, u.1 z = z) → g z = z := fun z o => g.commutes ⟨z, by rintro ⟨_, u, m, rfl⟩; exact o u m⟩
  exact ⟨⟨g.restrictScalars L, (hs_mem _).2 fun z o => k z fun u _ => (hs_mem _).1 u.2 z o⟩, mem_unramifiedKernel_of_fixes_fixedField_via_galois f d c _ k, e⟩
theorem exists_sa_mul_of_forall_level (σ : Ω ≃ₐ[L] Ω) (H : ∀ (U : Subgroup (ProPGrothendieck.Ge L)) [U.Normal] [Finite (ProPGrothendieck.Ge L ⧸ U)], (∀ q, q.Prime → q ∣ U.index → q ∈ P) → openKernelUnramifiedOutside L C (QuotientGroup.mk' U) →
    ∃ g : ProPGrothendieck.Ge L, ∀ u v : ProPGrothendieck.Ge L, (∀ x, v.1 (σ x) = σ (u.1 x)) → g * v * g⁻¹ * u⁻¹ ∈ U) : ∃ g : ProPGrothendieck.Ge L, ActsTriviallyOnProGroup P L C (g.1 * σ).toRingEquiv := by
  have := compactSpace_Ge L
  let A := {U : Subgroup (ProPGrothendieck.Ge L) | U.Normal ∧ IsOpen (U : Set (ProPGrothendieck.Ge L)) ∧ (∀ q, q.Prime → q ∣ U.index → q ∈ P) ∧
    ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → ∀ s : ProPGrothendieck.Ge L, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U}
  have : Nonempty A := ⟨⟨⊤, inferInstance, isOpen_univ, fun q u v => (u.not_dvd_one (by simpa using v)).elim, fun _ _ _ _ _ => trivial⟩⟩
  have cl : ∀ U : A, IsClosed {g : ProPGrothendieck.Ge L | ∀ u v : ProPGrothendieck.Ge L, (∀ x, v.1 (σ x) = σ (u.1 x)) → g * v * g⁻¹ * u⁻¹ ∈ U.1} := fun U => by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => (U.1.isClosed_of_isOpen U.2.2.1).preimage (f := fun g => g * v * g⁻¹ * u⁻¹) (((continuous_mul_const v).mul continuous_inv).mul continuous_const)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (fun ⟨U, _, u1, u2, u3⟩ ⟨V, _, v1, v2, v3⟩ => ⟨⟨U ⊓ V, inferInstance, u1.inter v1, fun q u v => by
      rw [← Subgroup.relIndex_mul_index (inf_le_right (a := U)), Subgroup.inf_relIndex_right] at v
      exact (u.dvd_mul.1 v).elim (fun v => u2 q u (v.trans (Subgroup.relIndex_dvd_index_of_normal ..))) (v2 q u), fun W a b s c => ⟨u3 W a b s c, v3 W a b s c⟩⟩,
        fun _ o u v e => (o u v e).1, fun _ o u v e => (o u v e).2⟩)
    (fun ⟨U, _, u1, u2, u3⟩ => by
      have := U.quotient_finite_of_isOpen u1
      exact H U u2 ⟨by rwa [QuotientGroup.ker_mk'], fun W a b s c => (QuotientGroup.eq_one_iff s).2 (u3 W a b s c)⟩) (fun U => (cl U).isCompact) cl
  have k : ∀ u v : ProPGrothendieck.Ge L, (∀ x, v.1 (σ x) = σ (u.1 x)) → g * v * g⁻¹ * u⁻¹ ∈ NuS L C P := fun u v e => Subgroup.mem_sInf.2 fun U m => Set.mem_iInter.1 hg ⟨U, m⟩ u v e
  have cj : ∀ (τ : Ω ≃ₐ[L] Ω) (u : ProPGrothendieck.Ge L), τ * u.1 * τ⁻¹ ∈ ProPGrothendieck.Ge L := fun τ u => (hs_mem _).2 fun x o =>
    (congrArg τ ((hs_mem _).1 u.2 _ (o.algHom (τ.symm.restrictScalars K).toAlgHom))).trans (τ.apply_symm_apply x)
  refine ⟨g, fun u => ⟨g * ⟨_, cj σ u⟩ * g⁻¹, ⟨_, cj σ⁻¹ (g⁻¹ * u * g)⟩, fun x => ⟨by simp, by simp⟩, k u _ (by simp), ?_⟩⟩
  simpa [mul_assoc] using inv_mem (k ⟨_, cj σ⁻¹ (g⁻¹ * u * g)⟩ (g⁻¹ * u * g) (by simp))
end
theorem tripod_free_factor_of_lemmas (gs : SubPadicGaloisFieldClass) (cf : TrivialActionPreservesCusps) (u4 : U4) (u2 : U2) (da : DJa) (dn : DJn) (db : DJb) (dt : DJt) (dg : DJg) : GenericPunctureDegeneration := by
  intro p _ P K Ω _ _ _ _ _ L _ C p2 pP gK fg d fC na hP Ω' _ _ _ F J M D h c2 t E tp
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := h.2.2.2.2.1
  have := hs_alg h.1
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one ((trdeg_eq_of_isAlgebraic_intermediateField L).trans d) t tp.1
  have e0 := (gs p K K gK).1
  obtain ⟨e1⟩ := (gs p L L ((gs p K L gK).2 (fg_top_iff.2 (essFiniteType_iff.2 fg)))).1
  obtain ⟨fM, cM, -, -, r, rs, hr, -⟩ := u4 p P K Ω L C p2 pP gK fg d fC na hP Ω' F J M D h
  obtain ⟨V, v, vc⟩ : ∃ V, IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L Ω) ∈ C := let ⟨W, w⟩ := c2; ⟨W 0, (w 0).1, (w 0).2.1⟩
  obtain ⟨x, u, n, S, B, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3⟩ := dg p K Ω L C e0 fg d fC V v
  have G : djG C V x u n S B := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, v, fg, d⟩
  clear a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3
  obtain ⟨l, z, z0, bz⟩ := db p K Ω L C e0 fg d fC c2 V v vc
  obtain ⟨P₀, p0, p1, p3⟩ := exists_place_containing_range_of_pu d h
  obtain ⟨m, y, y0, by'⟩ := db p F Ω' M D ⟨e1.comp ((IsAlgClosed.lift : Ω →ₐ[L] _).toRingHom.comp (IsAlgClosed.lift : _ →ₐ[F] Ω).toRingHom)⟩ fM h.2.2.2.1 h.2.2.2.2.2.1
    (cM 1 ⟨fun _ => V, fun _ => ⟨v, vc, fun _ _ _ _ => Subsingleton.elim _ _⟩⟩) P₀ p0 p1
  have lm := freeBasis_rank_le h rs hr bz by' p3 y0
  obtain ⟨a, ba⟩ := dt p K Ω L C e0 fg d fC t E tp
  have tr : ∀ {y}, Transcendental K y → Transcendental Ω (J y / algebraMap Ω Ω' y) := fun {y} o q => transcendental_map_of_pu d h o (by
    have := q.mul (isAlgebraic_algebraMap y)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero _).2 fun e : y = 0 => o (e ▸ isAlgebraic_zero))] at this)
  obtain ⟨R, g⟩ := exists_gs_of_transcendental₂ V (fun m o => valuation_eq_one_of_isAlgebraic₄ v (isAlgebraic_natCast m) (Nat.cast_ne_zero.2 o)) (tr G.tx)
  obtain ⟨I, i, it⟩ : ∃ I : Ω →+* Ω', (∀ x, IsAlgebraic K x → I x = algebraMap Ω Ω' x) ∧ I t = J u / algebraMap Ω Ω' u := by
    have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (trdeg_algebraicClosure_eq_one d) t tp.1.algebraicClosure
    obtain ⟨I, e⟩ := u0_J tp.1.algebraicClosure (Ω' := Ω') fun o => tr G.tu (o.tower_top Ω)
    exact ⟨I, fun x o => I.commutes ⟨x, mem_algebraicClosure_iff.2 o⟩, e⟩
  obtain ⟨j, sj⟩ := residue_curve_group_lemma h G i it da tp g
  refine ⟨S, G.aS, fun s sS sa ⟨τ, t1, t2, t3⟩ => ?_⟩
  have al : ∀ x, IsAlgebraic K (s x) ↔ IsAlgebraic K x := fun x => isAlgebraic_algHom_iff (s.restrictScalars K).toAlgHom s.injective
  obtain ⟨w, mw, kw⟩ := exists_mem_nuS_preserving_valuationSubring fg d fC s V fun x o => (cf p P K Ω L C p2 pP gK fg d fC na s al sa x o).2 V v vc
  obtain ⟨η, n1, n2, n3⟩ := (u2 p P K Ω L C p2 pP gK fg d fC na hP Ω' F J M D h w).2 mw
  have k1 : ∀ z, (τ * η) (algebraMap Ω Ω' z) = algebraMap Ω Ω' (s (w.1 z)) := fun z => (congrArg τ (n1 z)).trans (t1 _)
  have k3 : ∀ c : ProPGrothendieck.Ge M, ∃ v : ProPGrothendieck.Ge M, (∀ x, v.1 ((τ * η) x) = (τ * η) (c.1 x)) ∧ v * c⁻¹ ∈ NuS M D P := exists_conj_mul_inv_mem_nuS_of_sa t3 n3
  have k4 : ∀ f ∈ L, (τ * η) (J f) = J f := fun f m => (congrArg τ (n2 f m)).trans (t2 f m)
  generalize τ * η = θ at k1 k3 k4
  have k2 : ∀ f ∈ Subfield.closure ((L : Set Ω) ∪ S), θ (J f / algebraMap Ω Ω' f) = J f / algebraMap Ω Ω' f := fun f m => by
    rw [map_div₀, k1, geometric_fixes_closure_union_algebraic w G.aS m, show s f = f from ringHom_eq_on_closure_union (s : Ω →+* Ω) (.id _) (fun f o => s.commutes ⟨f, o⟩) sS m]
    exact congrArg (· / _) (ringHom_eq_on_closure_union ((θ : Ω' →+* Ω').comp J) J k4 (fun f o => show θ (J f) = _ by rw [h.2.1 f (G.aS f o), k1, (hs_mem _).1 w.2 f (G.aS f o), sS f o]) m)
  obtain ⟨q, hq⟩ := exists_conj_of_gs_div h G i it g (R' := R.comap (θ : Ω' →+* Ω')) ⟨fun z => show θ _ ∈ R ↔ _ by rw [k1, g.1, kw], fun z o => by
    rw [← SurfaceActionWeightCriterion.valuation_map_eq_one_iff (e := (θ : Ω' →+* Ω')) (V := R) fun _ => Iff.rfl, map_sub, RingHom.coe_coe, k2 x G.mx, k1]
    exact g.2 _ ((kw z).2 o)⟩
  have k5 : ∀ z, IsAlgebraic K z → θ (q.1 (I z)) = I (s z) := fun z o => by rw [i z o, (fixes_constants_and_image_of_pu h q).1, k1, (hs_mem _).1 w.2 z o, i _ ((al z).2 o)]
  obtain ⟨σ, hσ⟩ := exists_algEquiv_restrict_of_fixes_base₂ (A := K⟮t⟯) I (q.1.toRingEquiv.trans θ) fun a => ringHom_eq_on_adjoin (K := K) (S := {t}) (f := ((q.1.toRingEquiv.trans θ : Ω' ≃+* Ω') : Ω' →+* Ω').comp I) (g := I)
    (fun c => (k5 _ (isAlgebraic_algebraMap c)).trans (congrArg I ((s.restrictScalars K).commutes c))) (fun _ e => e ▸ show θ (q.1 (I t)) = I t by rw [galois_apply_embedding_eq_self h G it, it, k2 u G.mu]) a.1 a.2
  replace hσ : ∀ z, θ (q.1 (I z)) = I (σ z) := hσ
  obtain ⟨c, hc⟩ := exists_sa_mul_of_forall_level (P := P) (C := E) σ fun U _ _ ix ad => by
    obtain ⟨ρ, ar, f⟩ := tripod_group_free_factor h G i it da dn vc bz z0 by' (by omega) ba g sj ad
    obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective U (ρ q)⁻¹
    refine ⟨c, fun b b' e => ?_⟩
    obtain ⟨v', e1, e2⟩ := k3 (q * j b * q⁻¹)
    have e3 : ∀ z, v'.1 (θ (q.1 z)) = θ (q.1 ((j b).1 z)) := fun z => (e1 _).trans (by simp)
    obtain ⟨b'', rfl⟩ := sj.2.1 v' fun z => by
      obtain ⟨z, rfl⟩ := (q.1.toRingEquiv.trans θ).surjective z
      exact (iff_of_eq (congrArg (· ∈ R) (e3 z))).trans ((hq _).trans (((sj.1 b).1 z).trans (hq z).symm))
    obtain rfl : b' = b'' := Subtype.ext (AlgEquiv.ext (σ.surjective.forall.2 fun z => I.injective (by rw [e, ← (sj.1 b'').2, ← hσ, ← hσ, e3, (sj.1 b).2])))
    have e4 : ρ _ = 1 := Subgroup.mem_sInf.1 e2 ρ.ker ⟨inferInstance, ar.1, fun o a b => ix o a (b.trans (by rw [Subgroup.index_ker]; exact Subgroup.card_subgroup_dvd_card _)), ar.2⟩
    have f' : ∀ b, ρ (j b) = QuotientGroup.mk' U b := DFunLike.congr_fun f
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, f', f'] at e4
    rw [← QuotientGroup.ker_mk' U, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hc, e4]
    group
  refine ⟨c.1 * σ, fun z o => ?_, hc⟩
  rw [AlgEquiv.mul_apply, I.injective ((hσ z).symm.trans (k5 z o)), (hs_mem _).1 c.2 _ ((al z).2 o)]
end ProPGrothendieck.HyperbolicCurves
