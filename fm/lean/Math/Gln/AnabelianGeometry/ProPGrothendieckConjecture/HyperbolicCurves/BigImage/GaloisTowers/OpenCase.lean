import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.CurvesInOneClosure

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField
theorem existsUnique_map_of_geometric_image_isOpen {m0 : ℕ} (gs : GT') (sc : TowerCompleteTargetOnePrime m0) {p : ℕ} [Fact p.Prime] {K K1 Ω Ω' E : Type} [Field K] [CharZero K] [Field K1] [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']
    [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω] [Algebra K Ω'] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] {L : IntermediateField K1 Ω} {L' : IntermediateField K Ω'} {C' : Set (ValuationSubring L')} {A : Finset Ω}
    {e : algebraicClosure K Ω' →ₐ[K] Ω} {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E} (vt : commonClosureTargetHypotheses p m0 C' j) (vh : VH A e φ j) (g1 : IsGaloisTowerOverSubPadic p m0 K1)
    {C} (cv : ProPGrothendieck.Cv L C) (op : IsOpen (((ProPGrothendieck.Ge L).map φ).subgroupOf ((ProPGrothendieck.Ge L').map j) : Set ((ProPGrothendieck.Ge L').map j))) : ∃! f, FieldHomInducesGroupHom e φ j f := by
  classical
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have := cv.2.2.2.1
  have := vt.cv.2.2.2.1
  have := isGalois_curveField_algClosure L'
  obtain ⟨i⟩ := nonempty_relAlgebraicClosure_ringHom_padicAlgCl (Ω' := Ω) gs g1
  have na : ∃ x ∈ ProPGrothendieck.Ge L, ∃ y ∈ ProPGrothendieck.Ge L, φ (x * y) ≠ φ (y * x) := by
    obtain ⟨_, _, hP, hB, _⟩ := geometric_image_proP_big_infinite gs vt
    obtain ⟨x, hx, y, hy, h⟩ := vt.nab
    obtain ⟨_, ⟨a, ha, a'⟩, _, ⟨b, hb, b'⟩, w⟩ := klC hP hB ⟨hmH j ⟨x, hx⟩, hmH j ⟨y, hy⟩, fun h' => h (by rw [map_mul, map_mul]; exact congrArg Subtype.val h')⟩ op
    exact ⟨a, ha, b, hb, fun o => w (Subtype.ext (by rw [map_mul, map_mul, a', b'] at o; exact o))⟩
  obtain ⟨J, z, hJ, hz⟩ := n1_emb cv vt.cv e
  have al : ∀ {x}, IsAlgebraic K x → IsAlgebraic K1 (J x) := fun h => (h.algHom J).tower_top K1
  obtain ⟨M, hM⟩ : ∃ M, M = adjoin K1 (J '' L') := ⟨_, rfl⟩
  have mM : ∀ x : L', J x ∈ M := fun x => hM ▸ subset_adjoin _ _ ⟨x, x.2, rfl⟩
  let I : L' →ₐ[K] M := ⟨(J.toRingHom.comp (algebraMap L' Ω')).codRestrict M mM, fun c => Subtype.ext (J.commutes c)⟩
  have aM : Algebra.IsAlgebraic M Ω := isAlgebraic_subfield_of_transcendental_mem cv _ hz M.toSubfield M.algebraMap_mem (mM z)
  obtain ⟨r, rc, hr⟩ := n1_res J mM
  have lift : ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω' ≃ₐ[L'] Ω'), (∀ x : algebraicClosure K Ω', J (t x) = s (J x)) → ∃ u : Ω ≃ₐ[M] Ω, r u = t ∧ restrictToConstants M u = restrictToConstants L s := fun s t cp => by
    obtain ⟨θ, a, b⟩ := n1_glue cv vt.cv J J (fun _ => rfl) z hz hz t s cp
    have f := n1_fix (S := J '' L') θ (by
      rintro _ ⟨x, m, rfl⟩
      exact (a x).trans (congrArg J (t.commutes ⟨x, m⟩)))
    exact ⟨.ofRingEquiv (f := θ.toRingEquiv) fun x => f x (hM.le x.2), AlgEquiv.ext fun x => J.toRingHom.injective ((hr _ x).trans (a x)), AlgEquiv.ext fun c => Subtype.ext (b c)⟩
  have lift' : ∀ s : Ω ≃ₐ[L] Ω, ∃ u : Ω ≃ₐ[M] Ω, j (r u) = φ s ∧ restrictToConstants M u = restrictToConstants L s := fun s => by
    obtain ⟨t, ht⟩ := vt.js (φ s)
    obtain ⟨u, rfl, b⟩ := lift s t fun x => by
      rw [hJ x]
      exact (hJ (restrictToConstants L' t x)).trans (vh.cmp s t ht.symm x _ rfl)
    exact ⟨u, ht, b⟩
  have ge : ∀ {N : IntermediateField K1 Ω} (u : Ω ≃ₐ[N] Ω), u ∈ ProPGrothendieck.Ge N ↔ restrictToConstants N u = 1 := fun u => (hm_mem u).trans
    ⟨fun h => AlgEquiv.ext fun c => Subtype.ext (h _ (mem_algebraicClosure_iff.1 c.2)), fun h x hx => (congrArg Subtype.val (DFunLike.congr_fun h ⟨x, mem_algebraicClosure_iff.2 hx⟩) :)⟩
  have c0 : ProPGrothendieck.Cv M ∅ := by
    refine ⟨?_, (trdeg_eq_of_isAlgebraic_intermediateField M).symm.trans ((trdeg_eq_of_isAlgebraic_intermediateField L).trans cv.2.1), bot_unique fun x hx => ?_, aM, Set.finite_empty⟩
    · obtain ⟨B, hB⟩ := vt.cv.1
      refine ⟨B.image J, ?_⟩
      rw [hM, Finset.coe_image]
      refine le_antisymm (adjoin.mono _ _ _ (Set.image_mono (hB ▸ subset_adjoin _ _))) (adjoin_le_iff.2 ?_)
      rintro _ ⟨x, m, rfl⟩
      exact (hB.ge.trans (adjoin_le_iff.2 fun y o => subset_adjoin K1 _ ⟨y, o, rfl⟩ : _ ≤ ((adjoin K1 (J '' B)).restrictScalars K).comap J)) m
    · obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K1)
        (⟨x, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx))⟩ : algebraicClosure K1 Ω)).2 fun σ => by
          obtain ⟨s, rfl⟩ := restrictToConstants_surjective₂ L cv.2.2.1 σ
          obtain ⟨u, -, b⟩ := lift' s
          rw [← b]
          exact Subtype.ext (u.commutes x)
      exact ⟨c, Subtype.ext (congrArg Subtype.val hc :)⟩
  let ρ : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge L' := (r.comp (ProPGrothendieck.Ge M).subtype).codRestrict _ fun u => (hm_mem _).2 fun x hx => J.toRingHom.injective ((hr _ x).trans ((hm_mem _).1 u.2 _ (al hx)))
  have ρs : Function.Surjective ρ := fun t => by
    obtain ⟨u, a, b⟩ := lift 1 t.1 fun x => congrArg J (geometricGroup_fixes_algebraicClosure L' t x)
    exact ⟨⟨u, (ge u).2 (b.trans (map_one _))⟩, Subtype.ext a⟩
  have nu : ∀ D, D.Finite → ∀ u, ρ u ∈ MaxProPUnramifiedKernel L' D p ↔ u ∈ MaxProPUnramifiedKernel M (placesLyingOver I D) p := fun D d =>
    n1_nu (J := (J : Ω' →+* Ω)) al ⟨vt.cv.1, vt.cv.2.1, vt.cv.2.2.1, vt.cv.2.2.2.1, d⟩ (n1_fin I c0 d) hM i (n1_iff J I (fun _ => rfl) D)
      ((rc.comp continuous_subtype_val).subtype_mk _) ρs fun u x => hr u.1 x
  have jn : ∀ s : ProPGrothendieck.Ge L', j s.1 = 1 ↔ s ∈ MaxProPUnramifiedKernel L' C' p := fun s => by
    rw [← MonoidHom.mem_ker, vt.jk]
    exact Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L').subtype_injective
  let j1 := (j.comp r).prod (restrictToConstants M)
  let φ1 : (Ω ≃ₐ[L] Ω) →* j1.range := (φ.prod (restrictToConstants L)).codRestrict _ fun s => let ⟨u, a, b⟩ := lift' s; ⟨u, Prod.ext a b⟩
  have ix := index_sup_centralizer_eq_zero_of_map_eq ((MonoidHom.fst _ _).comp j1.range.subtype) (H := (ProPGrothendieck.Ge M).map j1.rangeRestrict) (le_antisymm (by
    rintro _ ⟨_, ⟨u, m, rfl⟩, rfl⟩
    exact ⟨_, (ρ ⟨u, m⟩).2, rfl⟩) (by
    rintro _ ⟨t, m, rfl⟩
    obtain ⟨u, hu⟩ := ρs ⟨t, m⟩
    exact ⟨_, ⟨u, u.2, rfl⟩, congrArg (fun x : ProPGrothendieck.Ge L' => j x.1) hu⟩)) (by
      have : CompactSpace E := vt.js.compactSpace vt.jc
      have := φ.range.quotient_finite_of_isOpen vh.po
      refine ne_zero_of_dvd_ne_zero (Subgroup.index_ne_zero_of_finite (H := φ.range)) (Subgroup.index_dvd_of_le ?_)
      rintro _ ⟨s, rfl⟩
      exact ⟨φ1 s, rfl⟩) vt.ix
  have jc1 : Continuous j1.rangeRestrict := ((vt.jc.comp rc).prodMk (continuous_restrictToConstants₂ M)).subtype_mk _
  have pc1 : Continuous φ1 := (vh.pc.prodMk (continuous_restrictToConstants₂ L)).subtype_mk _
  have po1 : IsOpen (φ1.range : Set j1.range) := by
    have := compactSpace_Ge M
    have := isGalois_curveField_algClosure L
    have := (φ1.range.comap (j1.rangeRestrict.comp (ProPGrothendieck.Ge M).subtype)).quotient_finite_of_isOpen
      (Subgroup.isOpen_mono (H₁ := (((ProPGrothendieck.Ge L).map φ).subgroupOf ((ProPGrothendieck.Ge L').map j)).comap ((hmH j).comp ρ)) (by
        rintro u ⟨s, a, b⟩
        exact ⟨s, Subtype.ext (Prod.ext b (((ge s).1 a).trans ((ge _).1 u.2).symm))⟩)
      (op.preimage ((vt.jc.comp (rc.comp continuous_subtype_val)).subtype_mk _)))
    have := finiteIndex_of_finite_quotient_comap (j1.rangeRestrict.comp (ProPGrothendieck.Ge M).subtype) φ1.range fun x => by
      obtain ⟨u, rfl⟩ := j1.rangeRestrict_surjective x
      obtain ⟨s, hs⟩ := restrictToConstants_surjective₂ L cv.2.2.1 (restrictToConstants M u)
      obtain ⟨w, a, b⟩ := lift' s
      refine ⟨⟨u * w⁻¹, (ge _).2 (by rw [map_mul, map_inv, b, hs, mul_inv_cancel])⟩, s, ?_⟩
      change _ = (j1.rangeRestrict (u * w⁻¹))⁻¹ * _
      rw [← map_inv, ← map_mul, mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact Subtype.ext (Prod.ext a.symm b.symm)
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isCompact_range pc1).isClosed
  obtain ⟨f, ⟨θ, h1, h2, h3⟩, uq⟩ := exists_algEquiv_inducing_in_common_closure sc φ1 j1.rangeRestrict A (C' := placesLyingOver I C') ⟨vt.odd, g1, n1_fin I c0 vt.cv.2.2.2.2, jc1, j1.rangeRestrict_surjective, Subgroup.ext fun u => by
      rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker, Prod.ext_iff]
      refine ⟨fun ⟨a, b⟩ => ⟨⟨u, (ge u).2 b⟩, (nu _ vt.cv.2.2.2.2 _).1 ((jn _).1 a), rfl⟩, ?_⟩
      rintro ⟨v, m, rfl⟩
      exact ⟨(jn _).2 ((nu _ vt.cv.2.2.2.2 _).2 m), (ge _).1 v.2⟩, by
      obtain ⟨x, a, y, b, c⟩ := vt.nab
      obtain ⟨u, hu⟩ := ρs ⟨x, a⟩
      obtain ⟨w, hw⟩ := ρs ⟨y, b⟩
      obtain rfl : r u = x := congrArg Subtype.val hu
      obtain rfl : r w = y := congrArg Subtype.val hw
      rw [← map_mul r, ← map_mul r] at c
      exact ⟨u, u.2, w, w.2, fun o => c (congrArg (fun w : j1.range => w.1.1) o)⟩,
      Set.eq_empty_of_forall_notMem fun _ m => vt.hy.le m.2.2, ix⟩ cv
    (le_antisymm (fun x hx => (show adjoin K (A : Set Ω) ≤ (adjoin K1 (A : Set Ω)).restrictScalars K from adjoin_le_iff.2 (subset_adjoin K1 _)) (vh.gen.le ⟨⟨x, hx⟩, rfl⟩))
      (adjoin_le_iff.2 fun x hx => let ⟨y, o⟩ := vh.gen.ge (subset_adjoin K _ hx); o ▸ y.2)) pc1 po1
    (fun V a b s c => Subtype.ext (Prod.ext (vh.unr V (fun x => IsScalarTower.algebraMap_apply K K1 Ω x ▸ a _) b s c) ((ge _).1 (mem_geometric_of_inertia V a s c))))
    (fun s t o x hx => congrArg (fun w : j1.range => (w.1.2 ⟨x, mem_algebraicClosure_iff.2 hx⟩).1) o)
  refine ⟨(f.restrictScalars K).comp I, ⟨(θ.restrictScalars K).toAlgHom.comp J, fun x => (h1 _ (al (mem_algebraicClosure_iff.1 x.2))).trans (hJ x), fun x => h2 (I x), fun s t a => ?_⟩, ?_⟩
  · let u : Ω ≃ₐ[M] Ω := .ofRingEquiv (f := (θ.toRingEquiv.trans s.toRingEquiv).trans θ.symm.toRingEquiv) fun x => θ.symm_apply_eq.2 (by
      change s (θ x) = θ x
      rw [h2]; exact s.commutes _)
    have b : ∀ x, θ (u x) = s (θ x) := fun x => θ.apply_symm_apply _
    have : r u = t := AlgEquiv.ext fun x => J.toRingHom.injective ((hr u x).trans (θ.injective ((b _).trans (a x).symm)))
    rw [← this]
    exact congrArg (fun w : j1.range => w.1.1) (h3 s u b)
  · rintro g ⟨η, k1, k2, k3⟩
    have hη : Transcendental K1 (η z) := fun h => by
      obtain ⟨x, a, y, b, c⟩ := na
      have o : ∀ s ∈ ProPGrothendieck.Ge L, φ s = 1 := fun s m => (k3 s 1 fun x => ((hm_mem s).1 m _ (n1_tr vt.cv η (fun o => hz (al o)) h x)).symm).symm.trans (map_one j)
      exact c (by rw [o _ (mul_mem a b), o _ (mul_mem b a)])
    obtain ⟨ϑ, a, b⟩ := n1_glue cv vt.cv J η (fun x => (k1 x).trans (hJ x).symm) z hz hη 1 1 fun _ => rfl
    have le : M ≤ L.comap ϑ.toAlgHom := hM.le.trans (adjoin_le_iff.2 (by
      rintro _ ⟨x, m, rfl⟩
      exact (((a x).trans (k2 ⟨x, m⟩)).symm ▸ (g ⟨x, m⟩).2 : ϑ (J x) ∈ L)))
    let g1 : M →ₐ[K1] L := (ϑ.toAlgHom.comp M.val).codRestrict L.toSubalgebra fun x => le x.2
    have b' : ∀ x, IsAlgebraic K1 x → ϑ x = x := fun x hx => b ⟨x, mem_algebraicClosure_iff.2 hx⟩
    rw [← uq g1 ⟨ϑ, b', fun _ => rfl, fun s u o => Subtype.ext (Prod.ext (k3 s (r u) fun x => ?_) (AlgEquiv.ext fun c => Subtype.ext ?_))⟩]
    · exact AlgHom.ext fun x => Subtype.ext ((k2 x).symm.trans (a x).symm)
    · exact (a _).symm.trans ((congrArg ϑ (hr u x)).trans ((o _).trans (congrArg s (a x))))
    · exact (b (restrictToConstants M u c)).symm.trans ((o c).trans (congrArg s (b c)))
end ProPGrothendieck.HyperbolicCurves
