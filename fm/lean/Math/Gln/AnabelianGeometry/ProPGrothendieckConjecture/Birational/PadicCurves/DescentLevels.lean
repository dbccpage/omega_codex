import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.CompositumValuations

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {F M : IntermediateField K Ω} [Algebra.IsAlgebraic F Ω] {C : Set (ValuationSubring F)}
theorem descent_maxProPUnramifiedKernel (h : F ≤ M) (f : M.FG) (o : ∀ x ∈ M, ∀ s ∈ NuS F C Set.univ, s.1 x = x) (x : Ω) :
    (∀ s ∈ NuS M {V | V.comap (inclusion h : F →+* M) ∈ C} Set.univ, s.1 x = x) ↔ ∀ s ∈ NuS F C Set.univ, s.1 x = x := by
  have := hs_alg h
  have := compactSpace_Ge F
  have := compactSpace_Ge M
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (C := C) (fun _ => .rfl) (inclusion h : F →+* M) fun _ => rfl
  obtain ⟨G, g, w⟩ := klO (L := F) f
  rw [klE] at o
  rw [klE, klE]
  have l : primeSetResidualKernel Set.univ (klJ F C) ≤ ρ.range := fun s m => r4 s fun x y => o x y s m
  refine ⟨fun a s b => ?_, fun a s b => (r0 s x).symm.trans (a _ (klA ρ r1 r3.ge b))⟩
  obtain ⟨s, rfl⟩ := l b
  exact (r0 s x).trans (a s (klB ρ r1 r2 (Subgroup.isOpen_mono (H₁ := G.comap (Ge F).subtype) (fun s m => r4 s (w _ m)) (g.preimage continuous_subtype_val)) l (fun _ u g => klS g.1 rfl u) r3.le le_rfl b))
theorem mem_of_fixes_fixedField₂ (s : Ge F) (h : ∀ x, (∀ r ∈ NuS F C Set.univ, r.1 x = x) → s.1 x = x) : s ∈ NuS F C Set.univ := by
  have := compactSpace_Ge F
  have := hs_gal F
  have c : IsClosed (NuS F C Set.univ : Set (Ge F)) := by rw [NuS, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1
  exact (Subgroup.mem_map_iff_mem (Ge F).subtype_injective).1 ((InfiniteGalois.fixingSubgroup_fixedField ⟨(NuS F C Set.univ).map (Ge F).subtype, (c.isCompact.image continuous_subtype_val).isClosed⟩).le
    ((mem_fixingSubgroup_iff _ _).2 fun x m => h x fun r o => (mem_fixedField_iff _ _).1 m _ ⟨r, o, rfl⟩))
theorem cn_two_and_exists_commutator_not_mem_nuS [Algebra.IsAlgebraic ℚ K] {t : Ω} (n : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ Ω] (m : t ∈ F) (f : F.FG)
    (u : ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap F Ω) ∉ C → V.valuation t = 1 ∧ V.valuation (1 - t) = 1) :
    HyperbolicCurves.Cn' F C 2 ∧ ∀ p : ℕ, p.Prime → ∃ x y : Ge F, x * y * x⁻¹ * y⁻¹ ∉ NuS F C {p} := by
  refine ⟨?_, fun p hp => ?_⟩
  · obtain ⟨V, v, a⟩ := (HyperbolicCurves.exists_inertia_moving_root_of_coordinate 2 n rfl).1 0
    obtain ⟨V', v', b⟩ := (HyperbolicCurves.exists_inertia_moving_root_of_coordinate 2 n rfl).1 1
    rw [map_zero, sub_zero] at a
    rw [map_one, Valuation.map_sub_swap] at b
    have k : ∀ O : ValuationSubring Ω, O.valuation t < 1 → ¬ O.valuation (1 - t) < 1 := fun O a b => by simpa using O.valuation.map_add_lt a b
    have e : ∀ s : Ω ≃ₐ[F] Ω, s t = t := fun s => s.commutes ⟨t, m⟩
    refine ⟨![V, V'], Fin.forall_fin_two.2 ⟨⟨v, by_contra fun o => a.ne (u V v o).1, Fin.forall_fin_two.2 ⟨fun _ _ _ => rfl, fun s _ o => ?_⟩⟩,
      v', by_contra fun o => b.ne (u V' v' o).2, Fin.forall_fin_two.2 ⟨fun s _ o => ?_, fun _ _ _ => rfl⟩⟩⟩
    · obtain rfl : V.comap (s : Ω →+* Ω) = V' := o
      exact (k _ (by rwa [valuation_comap_algEquiv_lt_one_iff, e]) b).elim
    · obtain rfl : V'.comap (s : Ω →+* Ω) = V := o
      exact (k _ (by rwa [valuation_comap_algEquiv_lt_one_iff, e] at a) b).elim
  have := Fact.mk hp
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have al : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic ℚ x := fun x => ⟨(·.restrictScalars ℚ), (·.tower_top K)⟩
  have n' : Transcendental ℚ t := mt (al t).2 n
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (k := ℚ) (by rw [← trdeg_add_eq ℚ K, trdeg_eq_zero (R := ℚ), zero_add, ← hs_tr K⟮t⟯, (FinitelyGeneratedFields.Cv_adjoin_of_transcendental t n).2.1]) t n'
  obtain ⟨D, cv, tp⟩ := HyperbolicCurves.exists_cv_and_tp n'
  have l : ℚ⟮t⟯ ≤ F.restrictScalars ℚ := adjoin_simple_le_iff.2 m
  obtain ⟨ρ, r1, -, r0, -, r4⟩ := klR (L := ℚ⟮t⟯) (C := D) (M := F) al ((algebraMap ℚ⟮t⟯ Ω).codRestrict F fun x => l x.2) fun _ => rfl
  obtain ⟨S, e⟩ := f
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, w⟩ := klG (p := p) cv.1 cv.2.1 cv.2.2.2.2 ⟨ℚ_[p], _, _, ⟨∅, Subsingleton.elim _ _⟩, ⟨algebraMap _ _⟩⟩ (klE ℚ⟮t⟯ D {p} ▸ exists_commutator_not_mem_nuS_of_isAlgebraic cv tp p hp) (U := ρ.range)
    (Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (((isOpen_fixing_finset S).preimage continuous_subtype_val).mem_nhds (x := 1) fun _ _ => rfl) fun s o => r4 s fun x a =>
      w0_fix (.ofRingEquiv (f := s.1.toRingEquiv) fun c => (hs_mem _).1 s.2 _ ((al _).1 (isAlgebraic_algebraMap c))) o x (e.ge a)))
  refine ⟨x, y, fun o => w ?_⟩
  rw [klE] at o
  simpa only [map_mul, map_inv] using klA ρ r1 (J := klJ ℚ⟮t⟯ D) (J' := klJ F C) (fun s ⟨V, a, b, c⟩ => have v : IsPlaceTrivialOnConstants ℚ V := ⟨a.1, fun z q => a.2 z ((al z).2 q)⟩
    ⟨V, v, (tp.2 V v).2 (HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.2 (u V a b)), fun z q => by rw [r0]; exact c z q⟩) o
end
theorem mem_tower_iff_fixed₂ (X : CurveDefinedOverAlgebraicNumbers) (x : X.Ω) : x ∈ X.T ↔ ∀ s ∈ NuS X.F X.C Set.univ, s.1 x = x :=
  (mem_fixedField_iff _ x).trans ⟨fun h s m => h _ ⟨s, m, rfl⟩, fun h _ ⟨s, m, e⟩ => e ▸ h s m⟩
theorem descent_level_fixes_tower (bf : OpenCurveGroupBaseChange) {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) (X : CurveDefinedOverAlgebraicNumbers) (em : Nonempty (X.kb →+* PadicAlgCl p)) {K0 W : Type} [Field K0] [CharZero K0] [Algebra.IsAlgebraic ℚ K0] [Field W] [IsAlgClosed W] [Algebra K0 W]
    {φ : K0 →+* X.L} {J : W →+* X.Ω} {t : W} (H : dsH φ J t) (u1 : HyperbolicCurves.IsNonconstantCoveringUnit Set.univ X.F X.C (J t)) (u2 : HyperbolicCurves.IsNonconstantCoveringUnit Set.univ X.F X.C (1 - J t))
    (cu : ∀ V, IsPlaceTrivialOnConstants X.L V → V.comap (algebraMap X.F X.Ω) ∈ X.C → V.comap J ≠ ⊤) {M : IntermediateField X.L X.Ω} (h : X.F ≤ M) (f : M.FG) (u : J t ∈ M) (l : ∀ x ∈ M, x ∈ X.T) (k : ∀ x ∈ M, dsK X.L J x) :
    ∃ (E : IntermediateField K0 W) (C : Set (ValuationSubring E)), (∀ z, z ∈ E ↔ J z ∈ M) ∧ Algebra.trdeg K0 E = 1 ∧ C.Finite ∧ (∀ p : ℕ, p.Prime → ∃ x y : Ge E, x * y * x⁻¹ * y⁻¹ ∉ NuS E C {p}) ∧
      (HyperbolicCurves.IsNonconstantCoveringUnit Set.univ E C t ∧ HyperbolicCurves.IsNonconstantCoveringUnit Set.univ E C (1 - t)) ∧ (∀ z, (∀ s ∈ NuS E C Set.univ, s.1 z = z) ↔ J z ∈ X.T) ∧
      ∀ s : X.Ω ≃ₐ[X.L] X.Ω, (∀ y, IsAlgebraic X.L y → s y = y) → (∀ z, J z ∈ X.T → s (J z) = J z) → ∀ x ∈ X.T, s x = x := by
  obtain ⟨E, m⟩ : ∃ E : IntermediateField K0 W, ∀ z, z ∈ E ↔ J z ∈ M := ⟨(M.toSubfield.comap J).toIntermediateField fun c => show J _ ∈ M from H.c c ▸ M.algebraMap_mem _, fun _ => .rfl⟩
  obtain ⟨C, c⟩ : ∃ C : Set (ValuationSubring E), ∀ O, O ∈ C ↔ ∃ V, IsPlaceTrivialOnConstants X.L V ∧ V.comap (algebraMap X.F X.Ω) ∈ X.C ∧ (V.comap J).comap (algebraMap E W) = O := ⟨Set.ofPred _, fun _ => .rfl⟩
  obtain ⟨_, _⟩ := H.al m u
  have := H.a
  have n : Transcendental K0 t := mt H.aj H.n
  have fD := klF h f X.fin
  have fC : C.Finite := (fD.image fun O => O.comap ((J.comp (algebraMap E W)).codRestrict M fun z => (m _).1 z.2)).subset fun O o =>
    let ⟨V, _, a, b⟩ := (c O).1 o; ⟨V.comap (algebraMap M X.Ω), a, b⟩
  have d0 : Algebra.trdeg K0 E = 1 := by rw [hs_tr, ← hs_tr K0⟮t⟯, (FinitelyGeneratedFields.Cv_adjoin_of_transcendental t n).2.1]
  have d1 : Algebra.trdeg X.L M = 1 := by rw [hs_tr, ← hs_tr X.F, X.one]
  have us : ∀ z ∈ E, HyperbolicCurves.IsNonconstantCoveringUnit Set.univ X.F X.C (J z) → HyperbolicCurves.IsNonconstantCoveringUnit Set.univ E C z := fun z a b => ⟨mt H.aj b.1, fun s _ => s.1.commutes ⟨z, a⟩, fun O o q => by
    obtain ⟨V, v, rfl⟩ := H.pl.1 O o
    have z0 := (HyperbolicCurves.transcendental_inv_and_one_sub b.1).1
    have := (HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ z0).1 (b.2.2 V v fun y => q ((c _).2 ⟨V, v, y, rfl⟩))
    rw [← map_inv₀] at this
    exact (HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ ((map_ne_zero J).1 z0)).2 this⟩
  have v1 := us t ((m t).2 u) u1
  have v2 := us (1 - t) (sub_mem (one_mem E) ((m t).2 u)) (by rwa [map_sub, map_one])
  obtain ⟨cn, hy⟩ := cn_two_and_exists_commutator_not_mem_nuS n ((m t).2 u) (H.fg m u f) fun V a b => ⟨v1.2.2 V a b, v2.2.2 V a b⟩
  obtain ⟨r, r1, r2, r3⟩ := bf p ⟨K0, W, E, H.fg m u f, d0 ▸ one_ne_zero⟩ ⟨X.L, X.Ω, M, f, d1 ▸ one_ne_zero⟩ C _ J p2 cn d0 d1 fC fD em
    (fun x => mem_algebraicClosure_iff.trans (H.kb.trans mem_algebraicClosure_iff.symm)) (H.eq m u k) fun V v => ⟨fun a => ⟨cu V v a, (c _).2 ⟨V, v, a, rfl⟩⟩, fun ⟨a, b⟩ => by
      obtain ⟨V', v', b, e⟩ := (c _).1 b
      exact (congrArg (fun O : ValuationSubring M => O.comap (inclusion h : X.F →+* M) ∈ X.C) (H.cu m u k v v' a e.symm)).mpr b⟩
  replace r3 : ∀ s : Ge M, r s ∈ NuS E C Set.univ ↔ s ∈ NuS M {V | V.comap (inclusion h : X.F →+* M) ∈ X.C} Set.univ := SetLike.ext_iff.1 r3
  replace r2 : ∀ (s : Ge M) (z : W), s.1 (J z) = J ((r s).1 z) := r2
  have nu := fun x => (descent_maxProPUnramifiedKernel h f (fun x a => (mem_tower_iff_fixed₂ X x).1 (l x a)) x).trans (mem_tower_iff_fixed₂ X x).symm
  have q : ∀ z, (∀ s ∈ NuS E C Set.univ, s.1 z = z) ↔ J z ∈ X.T := fun z => (r1.forall.trans (forall_congr' fun s => imp_congr (r3 s) (J.injective.eq_iff.symm.trans (by rw [r2])))).trans (nu _)
  refine ⟨E, C, m, d0, fC, hy, ⟨v1, v2⟩, q, fun s a b x y => ?_⟩
  obtain ⟨g, e⟩ := exists_algEquiv_of_ringEquiv_fixes M s.toRingEquiv (H.fx m u k s a fun z o => b z (l _ ((m z).1 o)))
  have ge : g ∈ Ge M := (hs_mem _).2 fun z o => (e z).trans (a z o)
  exact (e x).symm.trans ((nu x).2 y ⟨g, ge⟩ ((r3 _).1 (mem_of_fixes_fixedField₂ _ fun z o => J.injective ((r2 _ z).symm.trans ((e _).trans (b z ((q z).1 o)))))))
end ProPGrothendieck.Birational₂
