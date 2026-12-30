import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TranscendenceInduction.Gluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotients

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {K Ω' E : Type} [Field K] [Field Ω'] [Algebra K Ω'] [Group E] [TopologicalSpace E] {L' : IntermediateField K Ω'}
  (C' : Set (ValuationSubring L')) (j : (Ω' ≃ₐ[L'] Ω') →* E)
structure n1T : Prop where
  odd : p ≠ 2
  gs : IsGaloisOverSubPadic p K
  cv : ProPGrothendieck.Cv L' C'
  jc : Continuous j
  js : Function.Surjective j
  jk : j.ker = (MaxProPUnramifiedKernel L' C' p).map (ProPGrothendieck.Ge L').subtype
  nab : ∃ x ∈ ProPGrothendieck.Ge L', ∃ y ∈ ProPGrothendieck.Ge L', j (x * y) ≠ j (y * x)
  hy : OneOfThreeCases (HasNonconstantProPUnit p L' C') (MaxProPUnramifiedKernel L' C' p ≠ MaxProPUnramifiedKernel L' ∅ p)
  ix : ((ProPGrothendieck.Ge L').map j ⊔ Subgroup.centralizer ((ProPGrothendieck.Ge L').map j)).index = 0
variable {p C' j}
theorem n1_em (gs : SubPadicGaloisFieldClass) (g : IsGaloisOverSubPadic p K) : Nonempty (algebraicClosure K Ω' →+* PadicAlgCl p) :=
  (gs p K K g).1.map fun i => i.comp (IsAlgClosed.lift (R := K) (M := AlgebraicClosure K) (S := algebraicClosure K Ω')).toRingHom
theorem map_geometric_group_proP_big_infinite (gs : SubPadicGaloisFieldClass) [CharZero K] [IsAlgClosed Ω'] [IsTopologicalGroup E] [T2Space E] (t : n1T p C' j) :
    CompactSpace ((ProPGrothendieck.Ge L').map j) ∧ TotallyDisconnectedSpace ((ProPGrothendieck.Ge L').map j) ∧ SecondMomentDistributions.ProP p ((ProPGrothendieck.Ge L').map j) ∧ Big p ((ProPGrothendieck.Ge L').map j) ∧
      Infinite ((ProPGrothendieck.Ge L').map j) := by
  have em := n1_em (Ω' := Ω') gs t.gs
  obtain ⟨-, -, cv, jc, -, jk, ab, -, -⟩ := t
  have : CharZero (algebraicClosure K Ω') := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have jn : ∀ s : ProPGrothendieck.Ge L', j s.1 = 1 ↔ s ∈ MaxProPUnramifiedKernel L' C' p := fun s => by
    rw [← MonoidHom.mem_ker, jk]
    exact Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L').subtype_injective
  have q := qt_hmH_of_trivial_on_Nu p C' j jc fun s hs => (jn s).2 hs
  obtain ⟨h1, h2, h3⟩ := (prp_holds p K Ω' L' C' cv).2 _ _ q
  refine ⟨h1, h2, h3, (curveProP_openSubgroups_holds p _ K Ω' L' C' _ cv q).2.2 em (Subgroup.ext fun s => ?_) ?_⟩
  · rw [← jn, MonoidHom.mem_ker, Subtype.ext_iff]; rfl
  · obtain ⟨x, hx, y, hy, h⟩ := ab
    refine ⟨hmH j ⟨x, hx⟩, hmH j ⟨y, hy⟩, fun h' => h ?_⟩
    rw [map_mul, map_mul]; exact congrArg Subtype.val h'

end
theorem index_sup_centralizer_eq_zero_of_map_eq {E F : Type} [Group E] [Group F] (f : F →* E) {G : Subgroup E} {H : Subgroup F} (h : H.map f = G) (n : f.range.index ≠ 0)
    (ix : (G ⊔ Subgroup.centralizer G).index = 0) : (H ⊔ Subgroup.centralizer H).index = 0 := by
  have le : H ⊔ Subgroup.centralizer H ≤ (G ⊔ Subgroup.centralizer G).comap f := sup_le (fun x m => Subgroup.mem_sup_left (h ▸ ⟨x, m, rfl⟩)) fun x m => Subgroup.mem_sup_right (by
    rw [← h]
    rintro _ ⟨y, o, rfl⟩
    rw [← map_mul, ← map_mul, m y o])
  have a := Subgroup.index_dvd_of_le le
  have b := Subgroup.index_dvd_of_le (inf_le_left (a := G ⊔ Subgroup.centralizer G) (b := f.range))
  rw [ix, zero_dvd_iff, ← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right] at b
  rw [Subgroup.index_comap, (mul_eq_zero.1 b).resolve_right n] at a
  exact zero_dvd_iff.1 a
section
variable {K K1 Ω Ω' : Type} [Field K] [Field K1] [Field Ω] [Field Ω'] [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω] [Algebra K Ω']
  {L' : IntermediateField K Ω'} {M : IntermediateField K1 Ω} (J : Ω' →ₐ[K] Ω) (I : L' →ₐ[K] M)
def placesLyingOver (D : Set (ValuationSubring L')) : Set (ValuationSubring M) :=
  {W | (∃ V, ProPGrothendieck.IsPlaceTrivialOnConstants K1 V ∧ V.comap (algebraMap M Ω) = W) ∧ W.comap (I : L' →+* M) ≠ ⊤ ∧ W.comap (I : L' →+* M) ∈ D}
theorem n1_iff [Algebra.IsAlgebraic L' Ω'] (h : ∀ x, (I x).1 = J x) (D) (V) (v : ProPGrothendieck.IsPlaceTrivialOnConstants K1 V) :
    V.comap (algebraMap M Ω) ∈ placesLyingOver I D ↔ V.comap (J : Ω' →+* Ω) ≠ ⊤ ∧ (V.comap (J : Ω' →+* Ω)).comap (algebraMap L' Ω') ∈ D := by
  have e : (V.comap (algebraMap M Ω)).comap (I : L' →+* M) = (V.comap (J : Ω' →+* Ω)).comap (algebraMap L' Ω') :=
    ValuationSubring.ext _ _ fun x => iff_of_eq (congrArg (· ∈ V) (h x))
  rw [placesLyingOver, Set.mem_ofPred_eq, e]
  exact ⟨fun ⟨_, a, b⟩ => ⟨fun o => a (by rw [o]; rfl), b⟩, fun ⟨a, b⟩ => ⟨⟨V, v, rfl⟩, fun o => a (valuationSubring_eq_top_of_isAlgebraic (A := L') _ fun x => o.ge (ValuationSubring.mem_top x)), b⟩⟩
theorem n1_fin [CharZero K1] [IsAlgClosed Ω] (cv : ProPGrothendieck.Cv M ∅) {D} (d : D.Finite) : ProPGrothendieck.Cv M (placesLyingOver I D) := by
  have : ∀ w : ValuationSubring L', ∃ x, w ≠ ⊤ → x ∉ w := fun w => by
    by_contra o
    push Not at o
    exact (o 0).1 (top_unique fun x _ => (o x).2)
  choose x hx using this
  obtain ⟨C, c, hC⟩ := exists_finite_places_integral_outside M cv (d.image fun w => (I (x w)).1).toFinset (by
    rw [Set.Finite.coe_toFinset]
    rintro _ ⟨w, -, rfl⟩
    exact (I (x w)).2)
  refine ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, c.subset ?_⟩
  rintro _ ⟨⟨V, v, rfl⟩, a, b⟩
  by_contra o
  exact hx _ a (hC V v o (by rw [Set.Finite.coe_toFinset]; exact ⟨_, b, rfl⟩))
end
theorem existsUnique_inducing_map_of_isOpen_image (gs : SubPadicGaloisFieldClass) (nug : NUg) {p : ℕ} [Fact p.Prime] {K K1 Ω Ω' E : Type} [Field K] [CharZero K] [Field K1] [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']
    [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω] [Algebra K Ω'] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] {L : IntermediateField K1 Ω} {L' : IntermediateField K Ω'} {C' : Set (ValuationSubring L')} {A : Finset Ω}
    {e : algebraicClosure K Ω' →ₐ[K] Ω} {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E} (vt : n1T p C' j) (vh : VH A e φ j) (g1 : IsGaloisOverSubPadic p K1)
    {C} (cv : ProPGrothendieck.Cv L C) (hn : ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) (op : IsOpen (((ProPGrothendieck.Ge L).map φ).subgroupOf ((ProPGrothendieck.Ge L').map j) : Set ((ProPGrothendieck.Ge L').map j))) : ∃! f, FieldHomInducesGroupHom e φ j f := by
  classical
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have := cv.2.2.2.1
  have := vt.cv.2.2.2.1
  have := isGalois_curveField_algClosure L'
  obtain ⟨i⟩ := n1_em (Ω' := Ω) gs g1
  have na : ∃ x ∈ ProPGrothendieck.Ge L, ∃ y ∈ ProPGrothendieck.Ge L, φ (x * y) ≠ φ (y * x) := by
    obtain ⟨_, _, hP, hB, _⟩ := map_geometric_group_proP_big_infinite gs vt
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
  have hy : OneOfThreeCases (HasNonconstantProPUnit p M (placesLyingOver I C')) (MaxProPUnramifiedKernel M (placesLyingOver I C') p ≠ MaxProPUnramifiedKernel M ∅ p) := by
    refine vt.hy.imp (And.imp_right ?_) (Or.imp_left (And.imp_right fun h o => h (Subgroup.ext fun t => ?_)))
    · rintro ⟨u, a, b, c⟩
      have u0 : u ≠ 0 := fun o => a (o ▸ isAlgebraic_zero)
      refine ⟨J u, fun h => hz (n1_tr vt.cv J a h z), fun s m => (hr s.1 u).symm.trans (congrArg J (b (ρ s) ((nu _ vt.cv.2.2.2.2 s).2 m))), fun V v n => ?_⟩
      rw [n1_val V ((map_ne_zero J).2 u0), ← map_inv₀]
      by_cases o : V.comap (J : Ω' →+* Ω) = ⊤
      · exact ⟨o.ge (ValuationSubring.mem_top u), o.ge (ValuationSubring.mem_top u⁻¹)⟩
      · exact (n1_val _ u0).1 (c (V.comap (J : Ω' →+* Ω)) ⟨o, fun x hx => v.2 _ (al hx)⟩ fun m => n ((n1_iff J I (fun _ => rfl) _ V v).2 ⟨o, m⟩))
    · obtain ⟨u, rfl⟩ := ρs t
      rw [nu _ vt.cv.2.2.2.2, nu _ Set.finite_empty, o, show placesLyingOver I ∅ = ∅ from Set.eq_empty_of_forall_notMem fun _ m => m.2.2]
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
  obtain ⟨k, _, _, _, sp⟩ := g1
  obtain ⟨f, ⟨θ, h1, h2, h3⟩, uq⟩ := nug p k K1 Ω j1.range L M C (placesLyingOver I C') φ1 j1.rangeRestrict vt.odd sp cv (n1_fin I c0 vt.cv.2.2.2.2)
    (((vt.jc.comp rc).prodMk (continuous_restrictToConstants₂ M)).subtype_mk _) j1.rangeRestrict_surjective (Subgroup.ext fun u => by
      rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker, Prod.ext_iff]
      refine ⟨fun ⟨a, b⟩ => ⟨⟨u, (ge u).2 b⟩, (nu _ vt.cv.2.2.2.2 _).1 ((jn _).1 a), rfl⟩, ?_⟩
      rintro ⟨v, m, rfl⟩
      exact ⟨(jn _).2 ((nu _ vt.cv.2.2.2.2 _).2 m), (ge _).1 v.2⟩)
    (let ⟨x, a, y, b, c⟩ := na; ⟨x, a, y, b, fun o => c (congrArg (fun w : j1.range => w.1.1) o)⟩)
    ((vh.pc.prodMk (continuous_restrictToConstants₂ L)).subtype_mk _) (fun s m => Subtype.ext (Prod.ext (hn s m) ((ge _).1 s.2)))
    (fun s t o x hx => congrArg (fun w : j1.range => (w.1.2 ⟨x, mem_algebraicClosure_iff.2 hx⟩).1) o) hy ix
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
