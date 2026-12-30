import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.Tripod.Places

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Polynomial AbsoluteGrothendieck
theorem exists_open_subgroup_mul_mem_inter {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {A Z U W : Subgroup G} [A.Normal] (a : IsClosed (A : Set G)) (z : IsClosed (Z : Set G))
    (u : IsOpen (U : Set G)) (w : IsOpen (W : Set G)) (h : ∀ s ∈ U, ∃ t ∈ A, t * s ∈ Z) : ∃ B : Subgroup G, IsOpen (B : Set G) ∧ ∀ s ∈ B, ∃ t ∈ A, t * s ∈ Z ∧ t * s ∈ W := by
  let f := (QuotientGroup.mk' A).comp Z.subtype
  have := U.quotient_finite_of_isOpen u
  have := W.quotient_finite_of_isOpen w
  have := U.finiteIndex_of_finite_quotient
  have := W.finiteIndex_of_finite_quotient
  have r : U.map (QuotientGroup.mk' A) ≤ f.range := by
    rintro _ ⟨s, m, rfl⟩
    obtain ⟨t, x, y⟩ := h s m
    exact ⟨⟨_, y⟩, by simp [f, (QuotientGroup.eq_one_iff t).2 x]⟩
  have : (((W.subgroupOf Z).map f).comap (QuotientGroup.mk' A)).FiniteIndex := ⟨by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective A), Subgroup.index_map]
    exact mul_ne_zero (Subgroup.finiteIndex_of_le le_sup_left).1 (ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero
      ((Subgroup.index_dvd_of_le r).trans (U.index_map_dvd (QuotientGroup.mk'_surjective A))))⟩
  have : CompactSpace Z := isCompact_iff_compactSpace.1 z.isCompact
  refine ⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex (((W.subgroupOf Z).map f).comap (QuotientGroup.mk' A))
    ((((W.isClosed_of_isOpen w).preimage continuous_subtype_val).isCompact.image (QuotientGroup.continuous_mk.comp continuous_subtype_val)).isClosed.preimage QuotientGroup.continuous_mk), ?_⟩
  rintro s ⟨y, m, e⟩
  refine ⟨y * s⁻¹, (QuotientGroup.eq_one_iff _).1 ?_, by simp, by simpa using Subgroup.mem_subgroupOf.1 m⟩
  rw [QuotientGroup.mk_mul, show ((y : G) : G ⧸ A) = s from e, QuotientGroup.mk_inv, mul_inv_cancel]
theorem exists_closed_subgroup_mem_iff_commutator_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : Subgroup G) {N : Subgroup G} [N.Normal] (cl : IsClosed (N : Set G)) :
    ∃ Z : Subgroup G, IsClosed (Z : Set G) ∧ ∀ s, s ∈ Z ↔ ∀ u ∈ A, s * u * s⁻¹ * u⁻¹ ∈ N := by
  obtain ⟨Z, z⟩ : ∃ Z : Subgroup G, ∀ s, s ∈ Z ↔ ∀ u ∈ A, s * u * s⁻¹ * u⁻¹ ∈ N :=
    ⟨(Subgroup.centralizer (QuotientGroup.mk' N '' A)).comap (QuotientGroup.mk' N), fun s => Set.forall_mem_image.trans (forall₂_congr fun u _ => by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm]; rfl)⟩
  refine ⟨Z, ?_, z⟩
  rw [show (Z : Set G) = ⋂ u ∈ A, {s | s * u * s⁻¹ * u⁻¹ ∈ N} from Set.ext fun s => (z s).trans (by simp only [Set.mem_iInter]; rfl)]
  exact isClosed_biInter fun u _ => cl.preimage (f := fun s => s * u * s⁻¹ * u⁻¹) (by fun_prop)
section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L M : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)} {P : Set ℕ}
theorem hasInfiniteOuterImage_of_extension (h : L ≤ M) (f : L.FG) (g : M.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (b : ∀ u ∈ NuS L C P, ∀ x ∈ M, u.1 x = x) (i : HasInfiniteOuterImage₂ P M (valuationSubringsOver h C)) : HasInfiniteOuterImage₂ P L C := fun U => by
  by_contra! n
  have := hs_alg h
  have := compactSpace_Ge L
  have := compactSpace_Ge M
  have := Ge_normal₃ L
  have := Ge_normal₃ M
  have := isGalois_of_isAlgClosed_of_charZero L
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, nm, cl, -⟩ := kl_main 2 P K Ω L M h C _ f g d c rfl
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (C := C) (fun _ => .rfl) (inclusion h : L →+* M) fun _ => rfl
  obtain ⟨H, o, w⟩ := klO (L := L) g
  have o' : IsOpen (ρ.range : Set (ProPGrothendieck.Ge L)) := Subgroup.isOpen_mono (H₁ := H.subgroupOf _) (fun s m => r4 s (w _ m)) (o.preimage continuous_subtype_val)
  generalize hN : (NuS L C P).map (ProPGrothendieck.Ge L).subtype = N at n nm cl
  obtain ⟨Z, zc, z⟩ := exists_closed_subgroup_mem_iff_commutator_mem (ProPGrothendieck.Ge L) cl
  obtain ⟨B, x, y⟩ := exists_open_subgroup_mul_mem_inter (isClosed_Ge L) zc U.isOpen o fun s m => (n s m).imp fun t e => ⟨e.1, (z _).2 e.2⟩
  let r := hsC (M1 := L) (M2 := M) 1 h
  obtain ⟨s, m, e⟩ := i ⟨B.comap r, x.preimage (hsC_cont 1 h)⟩
  obtain ⟨t, t1, t2, t3⟩ := y _ m
  obtain ⟨t, e'⟩ := r4 ⟨t, t1⟩ fun x o => (congrArg t (s.commutes ⟨x, o⟩).symm).trans (w _ t3 x o)
  obtain ⟨u, u1, u2⟩ := e t t.2
  have k : ∀ v : ProPGrothendieck.Ge M, (ρ v).1 = r v := fun v => AlgEquiv.ext (r0 v)
  obtain rfl := congrArg Subtype.val e'
  refine u2 ⟨⟨_, mul_mem (Subgroup.Normal.conj_mem ‹_› u u1 _) (inv_mem u1)⟩, ?_, rfl⟩
  have := (z _).1 t2 _ (ρ ⟨u, u1⟩).2
  rw [← hN, k, k, ← map_mul, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at this
  rw [klE] at b this ⊢
  exact klB ρ r1 r2 o' (fun u m => r4 u (b u m)) (fun _ u g => klS g.1 rfl u) r3.le subset_rfl ((Subgroup.mem_map_iff_mem Subtype.val_injective).1 (by rwa [Subgroup.subtype_apply, k]))
theorem apply_eq_of_mem_unramifiedKernel_univ {x : Ω} (h : ∀ s ∈ klJ L C, s.1 x = x) : ∀ s ∈ NuS L C Set.univ, s.1 x = x := fun s m => by
  have := compactSpace_Ge L
  have o : IsOpen (MulAction.stabilizer (ProPGrothendieck.Ge L) x : Set (ProPGrothendieck.Ge L)) := (isOpen_stabilizer_algEquiv L x).preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := (MulAction.stabilizer (ProPGrothendieck.Ge L) x).finiteIndex_of_finite_quotient
  rw [klE] at m
  exact (MulAction.stabilizer (ProPGrothendieck.Ge L) x).normalCore_le (Subgroup.mem_sInf.1 m _ ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ o)), fun _ _ _ => trivial, fun j m g => h _ (klS g.1 rfl m)⟩)
omit [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] in
theorem sa_symm {τ : Ω ≃+* Ω} (h : ActsTriviallyOnProGroup P L C τ) : ActsTriviallyOnProGroup P L C τ.symm := fun u => let ⟨v, w, a, b, c⟩ := h u
  ⟨w, v, fun x => ⟨τ.eq_symm_apply.2 (by rw [← (a _).2, τ.apply_symm_apply]), τ.eq_symm_apply.2 (by rw [← (a _).1, τ.apply_symm_apply])⟩, c, b⟩
theorem hasInfiniteOuterImage_tripodPlaces (fg : FiniteImageActsLinearly) (be : ThreePointBranchedMap) (cf : TrivialActionPreservesCusps) (p : ℕ) [Fact p.Prime] (p2 : p ≠ 2) (gs : IsGaloisOverSubPadic p K) {t : Ω} (n : Transcendental K t) (d : Algebra.trdeg K Ω = 1)
    (na : ∃ x y : ProPGrothendieck.Ge K⟮t⟯, x * y * x⁻¹ * y⁻¹ ∉ NuS K⟮t⟯ (tripodPlaces K t) {p}) (mi : MissesAlgebraicNumber K) : HasInfiniteOuterImage₂ Set.univ K⟮t⟯ (tripodPlaces K t) := by
  by_contra i
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  obtain ⟨d1, _⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K t) n
  have := isGalois_of_isAlgClosed_of_charZero K⟮t⟯
  have f : K⟮t⟯.FG := fg_adjoin_of_finite (by simp)
  obtain ⟨q, q0, q1⟩ := mi
  obtain ⟨a, a1, a2⟩ : ∃ a ∈ ((q.map (Int.castRingHom K)).map (algebraMap K Ω)).roots, a ∉ (algebraMap K Ω).range := by
    by_contra! o
    exact q1 (.of_splits_map _ (IsAlgClosed.splits _) o)
  have az : IsAlgebraic ℤ a := ⟨q, ne_zero_of_natDegree_gt q0, by
    have := (mem_roots'.1 a1).2
    rwa [IsRoot, eval_map_algebraMap, ← algebraMap_int_eq, aeval_map_algebraMap] at this⟩
  have ak : IsAlgebraic K a := az.extendScalars (algebraMap ℤ K).injective_int
  obtain ⟨s, hs⟩ : ∃ s : Ω ≃ₐ[K⟮t⟯] Ω, s a ≠ a := by
    by_contra! o
    obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K⟮t⟯) a).2 o
    obtain ⟨c, rfl⟩ := mem_bot.1 ((algebraicClosure_adjoin_transcendental_eq_bot n).le (mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 ak)))
    exact a2 ⟨c, rfl⟩
  obtain ⟨θ, h1, h2⟩ := fg p _ K Ω _ _ p2 (Set.mem_univ p) gs f d1 (finite_tripodPlaces n) na i (s.restrictScalars K) ⟨t, mem_adjoin_simple_self K t, n, s.commutes (AdjoinSimple.gen K t)⟩
    (fun x => ⟨fun m => s.injective (s.commutes ⟨_, m⟩) ▸ m, fun m => (s.commutes ⟨x, m⟩ : s x = x).symm ▸ m⟩) fun V => iff_of_eq (congrArg _ (comap_algEquiv_comap_algebraMap_eq _ V s).symm)
  obtain ⟨x, tx, hx⟩ := be K Ω t a n az
  have nx : Transcendental K x := fun o => n (mem_algebraicClosure_iff.1 (adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 o) tx))
  have fx := apply_eq_of_mem_unramifiedKernel_univ (L := K⟮t⟯) (C := tripodPlaces K t) (x := x) fun s ⟨V, v, c, e⟩ => (hx V v (valuation_mul_one_sub_eq_one_of_notMem_tripodPlaces n v c)).2.2.2 _ e
  have H : ∀ τ : Ω ≃ₐ[K] Ω, ActsTriviallyOnProGroup Set.univ K⟮t⟯ (tripodPlaces K t) τ.toRingEquiv → preservesFieldAndFourPlaces x (⟨a, mem_algebraicClosure_iff.2 ak⟩ : algebraicClosure K Ω) τ.toRingEquiv := fun τ h => by
    have c := cf p _ K Ω _ _ p2 (Set.mem_univ p) gs f d1 (finite_tripodPlaces n) na τ.toRingEquiv (fun x => isAlgebraic_algHom_iff τ.toAlgHom τ.injective) h
    refine ⟨fun c => ⟨⟨τ c, (map_mem_algebraicClosure_iff τ.toAlgHom).2 c.2⟩, rfl⟩, fun g u v => (c x fx).1 (.ofRingEquiv (f := g) fun y =>
      ringEquiv_fixes_adjoin_of_fixes_generators g {x} (fun c => u (algebraMap K _ c)) (by simpa using v) _ (adjoin_simple_le_iff.2 tx y.2)) ((mem_Ge_iff_fixes_algebraic ..).2 fun y m => u ⟨y, mem_algebraicClosure_iff.2 m⟩) v, fun V b => ?_⟩
    have k : ∀ w, (∀ s ∈ NuS K⟮t⟯ (tripodPlaces K t) Set.univ, s.1 w = w) → (V.valuation x = 1 → V.valuation (1 - x) = 1 → V.valuation (x - a) = 1 → w ∈ V) → τ w ∈ V → w ∈ V := fun w u v m => by
      by_contra o
      have pl : IsPlaceTrivialOnConstants K V := ⟨fun e => o (e.ge trivial), fun y m => b ⟨y, mem_algebraicClosure_iff.2 m⟩⟩
      exact o (((c w u).2 V pl (by_contra fun z => let ⟨a, b, c, _⟩ := hx V pl (valuation_mul_one_sub_eq_one_of_notMem_tripodPlaces n pl z); o (v a b c))).1 m)
    refine ⟨k x fx fun a _ _ => (mem_and_inv_mem_of_valuation_eq_one₂ a).1, fun c hc => k _ (fun s m => by rw [map_inv₀, map_sub, fx s m, (mem_Ge_iff_fixes_algebraic ..).1 s.2 (algebraMap _ Ω c) (mem_algebraicClosure_iff.1 c.2)]) fun u v w => (mem_and_inv_mem_of_valuation_eq_one₂ ?_).2⟩
    rcases hc with rfl | rfl | rfl
    exacts [by simpa using u, by rw [map_one, V.valuation.map_sub_swap, v], w]
  have := tripodFixed_key (by rw [← d, ← trdeg_add_eq K (algebraicClosure K Ω) (A := Ω), trdeg_eq_zero (R := K), zero_add]) nx.algebraicClosure (H (θ * s.restrictScalars K) h2) (H (θ * s.restrictScalars K).symm (sa_symm h2))
  exact hs ((h1 _ (ak.algHom (s.restrictScalars K).toAlgHom)).symm.trans this)
end
theorem infiniteImageOfUnitEquation_of_threePointBranchedMap (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (fg : FiniteImageActsLinearly) (be : ThreePointBranchedMap) (cf : TrivialActionPreservesCusps) : InfiniteImageOfUnitEquation := by
  rintro p _ _ K Ω _ _ _ _ _ L _ C p2 - g f d c - rfl ⟨u, ⟨n, a, b⟩, -, -, b'⟩ mi
  have d' := klT.symm.trans d
  obtain ⟨d1, _⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d' _ (mem_adjoin_simple_self K u) n
  have f1 : K⟮u⟯.FG := fg_adjoin_of_finite (by simp)
  have na := exists_commutator_notMem_nuS_tripod p n d' (gs p K K g).1
  have f2 : (L ⊔ K⟮u⟯).FG := fg_sup f f1
  refine hasInfiniteOuterImage_of_extension (M := L ⊔ K⟮u⟯) le_sup_left f f2 d c (fun s m => ?_) ((sm p _ K Ω _ _ p2 (Set.mem_univ p) g f1 d1 (finite_tripodPlaces n) na _ le_sup_right _ f2 (fun W w => ?_) (klF le_sup_left f2 c)).2.1
    (hasInfiniteOuterImage_tripodPlaces fg be cf p p2 g n d' na mi))
  · rw [show L ⊔ K⟮u⟯ = adjoin K ((L : Set Ω) ∪ {u}) by rw [adjoin_union, adjoin_self]]
    exact hs_fix s.1 fun x o => o.elim (fun o => s.1.commutes ⟨x, o⟩) fun o => o ▸ a s m
  obtain ⟨V, rfl⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := Ω) W
  have pl : IsPlaceTrivialOnConstants K V := ⟨by rintro rfl; exact w.2.elim (· trivial) (·.elim (· trivial) (· trivial)), fun x o => mem_valuationSubring_of_isIntegral_base V w.1 o.isIntegral⟩
  by_contra o
  exact w.2.elim (· (mem_and_inv_mem_of_valuation_eq_one₂ (b V pl o)).2) (·.elim (· ((inv_inv u).symm ▸ (mem_and_inv_mem_of_valuation_eq_one₂ (b V pl o)).1 :)) (· (mem_and_inv_mem_of_valuation_eq_one₂ (b' V pl o)).2))
end ProPGrothendieck.HyperbolicCurves
