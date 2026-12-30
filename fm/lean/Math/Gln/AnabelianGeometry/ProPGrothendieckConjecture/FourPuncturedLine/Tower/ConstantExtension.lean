import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.PlacesAndProPQuotient

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
section
variable {p : ℕ} [Fact p.Prime] {k Q K F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] {S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q} {T : BranchedGaloisCover k Q} {x : k} {u : T.KK}
  {P : Fin 4 → Place k T.KK} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F] [IsAlgClosed F] {ι : k →+* K}
omit [CharZero k] [IsAlgClosed k] in
theorem constantExtension_key {L Ω : Type} [Field L] [CharZero L] [Algebra k L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra k Ω] [IsScalarTower k L Ω] {J : Ω →+* F} {ε : L →+* F} {u : L} {u' : Ω}
    (eu : algebraMap L Ω u = u') (a' : Algebra.IsAlgebraic k⟮u'⟯ Ω) (hJ : ∀ a, J (algebraMap k _ a) = algebraMap _ F (ι a)) (he : ∀ z, J (algebraMap _ Ω z) = ε z)
    (sj : ∀ s : Ω ≃ₐ[k⟮u'⟯] Ω, ∃ t : F ≃ₐ[K⟮ε u⟯] F, ∀ z, J (s z) = t (J z)) (c : Cv K⟮ε u⟯ ∅) (y0 : ι x ≠ 0)
    (hk : ∀ s : Ge K⟮ε u⟯, (∀ z, s.1 (ε z) = ε z) ↔ s ∈ MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : K⟮ε u⟯, z.1 = cu (ε u) (algebraMap _ F (ι x)) i ∧ W.valuation z < 1} p)
    (a : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms K F) (σ : k ≃+* k) (a1 : ∀ c, a.1.2 (ι c) = ι (σ c)) (a2 : σ x = x) (a3 : a.1.1 (ε u) = ε u ∨ a.1.1 (ε u) = algebraMap _ F (ι x) / ε u) :
    ∀ w ∈ Set.range ε, a.1.1 w ∈ Set.range ε := by
  rintro _ ⟨z, rfl⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  have ju : J u' = ε u := eu ▸ he u
  obtain ⟨r, -, r1, r2⟩ := permuting_cusps_preserves_proP_quotient (p := p) c y0 a (by rw [a1, a2]) a3
  let φ := a.1.1.toRingHom.comp J
  obtain ⟨θ, hθ⟩ := SurfaceActionLimitTower.C.fin_hom (φ.comp (algebraMap k⟮u'⟯ Ω)) J fun y => map_mem_subfield_of_mem_adjoin φ J.fieldRange
    (fun b => ⟨algebraMap k _ (σ b), by rw [hJ, ← a1]; exact ((congrArg a.1.1 (hJ b)).trans (a.2 _)).symm⟩) (by
      show a.1.1 (J u') ∈ _
      rw [ju]
      obtain e | e := a3 <;> rw [e]
      exacts [⟨u', ju⟩, div_mem ⟨_, hJ x⟩ ⟨u', ju⟩]) y.2
  let _ := J.toAlgebra
  obtain ⟨w, hw⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ ((a'.isAlgebraic (algebraMap _ Ω z)).ringHom_of_comp_eq θ φ θ.injective (RingHom.ext hθ))
  replace hw : J w = a.1.1 (ε z) := hw.trans (congrArg a.1.1 (he z))
  obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) w).2 fun γ => by
    obtain ⟨s, o⟩ := sj (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun y => map_mem_subfield_of_mem_adjoin (RingHom.id Ω) ((γ : Ω →+* Ω).eqLocusField (.id Ω))
      (fun b => by rw [IsScalarTower.algebraMap_apply k L Ω]; exact γ.commutes _) (eu ▸ γ.commutes u) y.2)
    have := (hk _).2 (r2 _ ((hk ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed _ s⟩).1 fun y => by
      rw [← he y]
      exact (o _).symm.trans (congrArg J (γ.commutes y)))) z
    refine J.injective ((o w).trans ?_)
    rw [hw, ← r1 ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed _ s⟩, this]
  exact ⟨b, (he b).symm.trans hw⟩
theorem exists_ov_lift_constant_extension {ε : T.KK →+* F} (c : Cv K⟮ε u⟯ ∅) (e1 : ∀ a, ε (algebraMap k _ a) = algebraMap _ F (ι a)) {h : Ge K⟮ε u⟯ →* Q}
    (hh : ∀ s z, ε (T.af (h s) z) = s.1 (ε z)) (hs : Function.Surjective h) (y0 : ι x ≠ 0)
    (key : ∀ (a : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms K F) (σ : k ≃+* k), (∀ c, a.1.2 (ι c) = ι (σ c)) → σ x = x → a.1.1 (ε u) = ε u ∨ a.1.1 (ε u) = algebraMap _ F (ι x) / ε u →
      ∀ w ∈ Set.range ε, a.1.1 w ∈ Set.range ε)
    (a : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms K F) (σ : k ≃+* k) (a1 : ∀ c, a.1.2 (ι c) = ι (σ c)) (a2 : σ x = x) (a3 : a.1.1 (ε u) = ε u ∨ a.1.1 (ε u) = algebraMap _ F (ι x) / ε u) :
    ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ ∀ z, ε (τ z) = a.1.1 (ε z) := by
  have ay : a.1.1 (algebraMap _ F (ι x)) = algebraMap _ F (ι x) := (a.2 _).trans (by rw [a1, a2])
  have i1 : ∀ z, a⁻¹.1.1 z = a.1.1.symm z := fun _ => rfl
  have i2 : ∀ z, a⁻¹.1.2 z = a.1.2.symm z := fun _ => rfl
  have k2 := key a⁻¹ σ.symm (fun b => by rw [i2, RingEquiv.symm_apply_eq, a1, σ.apply_symm_apply]) (σ.symm_apply_eq.2 a2.symm) (by
    rw [i1, RingEquiv.symm_apply_eq, RingEquiv.symm_apply_eq, map_div₀, ay]
    exact a3.imp Eq.symm fun e => by rw [e, div_div_cancel₀ ((map_ne_zero _).2 y0)])
  obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_range ε a.1.1 fun w => ⟨fun o => by simpa only [i1, RingEquiv.symm_apply_apply] using k2 _ o, key a σ a1 a2 a3 w⟩
  obtain ⟨r, r0, r1, -⟩ := permuting_cusps_preserves_proP_quotient (p := 2) c y0 a (by rw [a1, a2]) a3
  obtain ⟨κ, hκ⟩ := exists_mulAut_of_preserves_fixedField T.inj T.lin.2 τ fun z => by
    rw [hs.forall, (hs.comp r0).forall]
    exact forall_congr' fun s => by rw [← ε.injective.eq_iff, ← ε.injective.eq_iff, Function.comp, hh, hh, hτ, ← r1, a.1.1.injective.eq_iff]
  exact ⟨τ, κ, ⟨fun b => ε.injective (by rw [hτ, e1, e1, ← a1]; exact a.2 _), hκ, fun _ b => absurd b (Finset.notMem_empty _)⟩, hτ⟩
theorem exists_tower_embedding_constant_extension (H : IsTowerOverFourPuncturedLine S T x u P) (hι : Nonempty (K →+* PadicAlgCl p)) (ι : k →+* K) (v : F) (c : Cv K⟮v⟯ ∅) :
  ∃ (ε : T.KK →+* F) (h : Ge K⟮v⟯ →* Q), ε u = v ∧ (∀ a, ε (algebraMap k _ a) = algebraMap _ F (ι a)) ∧ (∀ s z, ε (T.af (h s) z) = s.1 (ε z)) ∧ Continuous h ∧ Function.Surjective h ∧
    h.ker = MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : K⟮v⟯, z.1 = cu v (algebraMap _ F (ι x)) i ∧ W.valuation z < 1} p ∧
    (∀ i W, IsPlaceTrivialOnConstants K W → W.valuation (cu v (algebraMap _ F (ι x)) i) < 1 → ∃ q, h '' {s | ∀ z ∈ W, s.1 z ∈ W} = Set.range fun a => q * S.c i a * q⁻¹) ∧
    ∀ (a : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms K F) (σ : k ≃+* k), (∀ c, a.1.2 (ι c) = ι (σ c)) → σ x = x → a.1.1 v = v ∨ a.1.1 v = algebraMap _ F (ι x) / v → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ ∀ z, ε (τ z) = a.1.1 (ε z) := by
  have ⟨x0, _, t, fe, ⟨_, p2⟩, pv⟩ := H
  have ha := c.2.2.2.1
  have n := transcendental_of_curve c
  have gl : IsGalois k⟮u⟯ T.KK := fe ▸ tower_isGalois_fixedField_top T
  have f0 : ∀ z, z ∈ k⟮u⟯ ↔ ∀ d, T.af d z = z := fun z => fe ▸ tower_mem_fixedField_top_iff T z
  have ga : ∀ τ : RingAut T.KK, (∀ z : k⟮u⟯, τ z = z) → ∃ d, τ = T.af d := fun τ o =>
    (((ga_holds₂ k Q T).2.1 ⊤ isOpen_univ).2.2 τ fun z m => o ⟨z, fe.ge m⟩).imp fun _ => And.right
  let Ω := AlgebraicClosure T.KK
  let u' := algebraMap T.KK Ω u
  have : Algebra.IsAlgebraic k⟮u⟯ Ω := .trans _ T.KK _
  have a' : Algebra.IsAlgebraic k⟮u'⟯ Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := k⟮u⟯) _ fun a =>
    map_mem_subfield_of_mem_adjoin (algebraMap T.KK Ω) k⟮u'⟯.toSubfield (fun c => k⟮u'⟯.algebraMap_mem c) (mem_adjoin_simple_self k u') a.2
  obtain ⟨J, hJ, ju⟩ := exists_semilinear_embedding_of_transcendental (u := u') ι ((transcendental_algebraMap_iff (algebraMap T.KK Ω).injective).2 t) n
  obtain ⟨ε, he⟩ : ∃ ε : T.KK →+* F, ∀ z, J (algebraMap _ Ω z) = ε z := ⟨J.comp (algebraMap _ Ω), fun _ => rfl⟩
  have e1 : ∀ a, ε (algebraMap k _ a) = algebraMap _ F (ι a) := fun a => (he _).symm.trans (hJ a)
  have sj := fun s => AbsoluteGenusZero.exists_algEquiv_extending ι J hJ _ K⟮v⟯ (ju ▸ adjoin_map_eq_adjoin_image hJ u') u' a' (ju ▸ n) s
  obtain rfl : ε u = v := (he u).symm.trans ju
  have ec : ∀ i, ε (cu u (algebraMap k _ x) i) = cu (ε u) (algebraMap _ F (ι x)) i := fun i => by rw [ringHom_map_cuspCoordinate, e1]
  have ex : ∀ s : Ge K⟮ε u⟯, ∃ d, ∀ z, ε (T.af d z) = s.1 (ε z) := fun s => by
    obtain ⟨τ, a1, a2⟩ := exists_ringAut_restrict_fixing_base (F := k⟮u⟯) ε (s.1 : F →+* F) fun z => s.1.commutes ⟨_, (adjoin_map_eq_adjoin_image e1 u).ge (subset_adjoin _ _ ⟨z, z.2, rfl⟩)⟩
    obtain ⟨d, rfl⟩ := ga τ a1
    exact ⟨d, a2⟩
  have eq : ∀ {d d'}, (∀ z, ε (T.af d z) = ε (T.af d' z)) → d = d' := fun o => T.inj (RingEquiv.ext fun z => ε.injective (o z))
  choose f hf using ex
  obtain ⟨h, hh⟩ : ∃ h : Ge K⟮ε u⟯ →* Q, ∀ s z, ε (T.af (h s) z) = s.1 (ε z) :=
    ⟨.mk' f fun s t => eq fun z => by rw [map_mul, RingAut.mul_apply, hf, hf, hf]; rfl, hf⟩
  have h1 : ∀ s, (∀ z, s.1 (ε z) = ε z) → h s = 1 := fun s o => eq fun z => by rw [hh, o, map_one]; rfl
  have hc : Continuous h := continuous_of_isLocallyConstant_action T.inj T.lin.2 h fun z => (IsLocallyConstant.iff_exists_open _).2 fun s =>
    ⟨_, (CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq (ε z) (s.1 (ε z))).preimage continuous_subtype_val, rfl, fun t o => ε.injective (by rw [hh, hh]; exact o)⟩
  have hs : Function.Surjective h := fun d => by
    obtain ⟨s, o⟩ := AbsoluteGenusZero.exists_algEquiv_extending ι ε e1 _ _ (adjoin_map_eq_adjoin_image e1 u) u inferInstance n (AlgEquiv.ofRingEquiv (f := T.af d) fun z => (f0 _).1 z.2 d)
    exact ⟨⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed _ s⟩, eq fun z => (hh _ z).trans (o z).symm⟩
  have rs : ∀ V, IsPlaceTrivialOnConstants K V → ∀ z ∈ V, ∃ c : K, V.valuation (z - algebraMap _ F c) < 1 := fun V o =>
    rational_residue_of_isAlgebraic _ F _ ha ⟨V, fun c => o.2 _ (isAlgebraic_algebraMap c), o.1⟩
  have cs : ∀ V, IsPlaceTrivialOnConstants K V → ∀ a, algebraMap k _ a ∈ V.comap ε := fun V o a => by
    rw [ValuationSubring.mem_comap, e1]; exact o.2 _ (isAlgebraic_algebraMap _)
  have hk := ker_eq_maxProP_unramified_off_cusps S hι c (ι x) hc hs fun V o s l s1 => by
    obtain ⟨i, d, m⟩ := p2 ⟨V.comap ε, cs V o, fun e => s1 (h1 s fun z => by
      have a : ∀ z, ε z ∈ V := fun z => e.ge (ValuationSubring.mem_top z)
      have := l _ (a z)
      rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← hh, ← map_sub, ← map_inv₀, map_sub, hh] at this
      exact sub_eq_zero.1 (this.resolve_right fun b => b (a _)))⟩ _ s1 fun z => by
        show ε _ ∈ V ↔ ε _ ∈ V
        rw [hh]
        exact (mem_iff_map_mem_iff_valuation_sub_lt_one (k := K) V s.1.toRingEquiv (fun a => s.1.commutes (algebraMap K _ a)) (rs V o)).2 l _
    have := (AbsoluteGenusZero.valuation_ringAut_lt_one_iff (W := V.comap ε) (T.af d) (fun z => (m z).symm) _).2 (pv i)
    rw [(f0 _).1 (cuspCoordinate_mem_adjoin u x i), comap_valuation_lt_one_iff₁₈, ec] at this
    exact ⟨i, this⟩
  refine ⟨ε, h, rfl, e1, hh, hc, hs, hk, image_stabilizer_eq_conj_cusp_group H c e1 hh hs, fun a σ a1 a2 a3 => ?_⟩
  have y0 : ι x ≠ 0 := (map_ne_zero ι).2 x0
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k _).injective
  have key := constantExtension_key (p := p) rfl a' hJ he sj c y0 fun s => ⟨fun o => hk.le (h1 s o), fun o z => by rw [← hh, hk.ge o, map_one]; rfl⟩
  exact exists_ov_lift_constant_extension c e1 hh hs y0 key a σ a1 a2 a3
end
theorem towerOverMoreConstants_holds : TowerOverMoreConstants := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H ι _ _ _ _ v _ e c => e ▸ exists_tower_embedding_constant_extension H ⟨.id _⟩ ι v c
end ProPGrothendieck.FourPuncturedLine.G
