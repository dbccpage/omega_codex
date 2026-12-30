import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.CurveStructure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.CurveGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.Generators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {C : Set (ValuationSubring M)}
theorem exists_curve_field_of_open_subgroup (v : Cv M C) (U : Subgroup (ProPGrothendieck.Ge M)) (o : IsOpen (U : Set (ProPGrothendieck.Ge M))) :
    ∃ L, M ≤ L ∧ Cv L ∅ ∧ ∀ u : ProPGrothendieck.Ge M, u ∈ U ↔ ∀ z ∈ L, u.1 z = z := by
  have := v.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  let W : ClosedSubgroup (X.Ω ≃ₐ[M] X.Ω) := ⟨U.comap (geometricGroupEquiv₂ M).toMonoidHom, (U.isClosed_of_isOpen o).preimage (continuous_geometricGroupEquiv M)⟩
  have e : ∀ u : ProPGrothendieck.Ge M, u ∈ U ↔ ∀ z ∈ (fixedField W.1).restrictScalars (Qb p), u.1 z = z := fun u =>
    (SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) u.1).symm.trans (mem_fixingSubgroup_iff _ _)
  have l : M ≤ (fixedField W.1).restrictScalars (Qb p) := fun x m => (fixedField W.1).algebraMap_mem ⟨x, m⟩
  exact ⟨_, l, AbsoluteGenusZero.cv_of_isOpen_fixing v l (by convert o using 1; exact Set.ext fun u => (e u).symm), e⟩
variable (M) in
def placeStabilizingElements : Set (ProPGrothendieck.Ge M) := {δ | ∃ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W ∧ ∀ z, z ∈ W ↔ δ.1 z ∈ W}
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {k : ProPGrothendieck.Ge M →* Q}
omit [IsTopologicalGroup Q] in
theorem exists_place_iff_mem_image_placeStabilizing (G : IsProPCurveGroup p C k) [CharZero (algebraicClosure (Qb p) X.Ω)] [IsAlgClosed (algebraicClosure (Qb p) X.Ω)] {T e} (R : Rep M k T e) (g : Q) :
    (∃ P : Place (algebraicClosure (Qb p) X.Ω) T.KK, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af g P P) ↔ ∃ δ ∈ placeStabilizingElements M, k δ = g := by
  have := G.1.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have m : ∀ c : algebraicClosure (Qb p) X.Ω, algebraMap _ X.Ω c ∈ M := fun c => by
    obtain ⟨a, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (mem_algebraicClosure_iff.1 c.2)
    exact (e ▸ M.algebraMap_mem a : c.1 ∈ M)
  let _ : Algebra (algebraicClosure (Qb p) X.Ω) M := ((algebraMap _ X.Ω).codRestrict M m).toAlgebra
  have : IsScalarTower (algebraicClosure (Qb p) X.Ω) M X.Ω := .of_algebraMap_eq fun _ => rfl
  refine (exists_place_stabilizer_lift (π := k.comp (geometricGroupEquiv₂ M).toMonoidHom) (e := e) (G.2.1.comp (continuous_geometricGroupEquiv M)) (G.2.2.1.comp (geometricGroupEquiv₂ M).surjective)
    ⟨fun x => (R.1 x).trans ⟨fun h s a => h _ a, fun h s a => h s.1 a⟩, fun s z => R.2 _ z⟩ g).trans ⟨?_, ?_⟩
  · rintro ⟨δ, ⟨O, h⟩, rfl⟩
    exact ⟨geometricGroupEquiv₂ M δ, ⟨O.1, Pl_Qb_iff_Pl_padic.1 ⟨O.2.2, fun x a => O.2.1 ⟨x, mem_algebraicClosure_iff.2 a⟩⟩, h⟩, rfl⟩
  · rintro ⟨δ, ⟨W, v, h⟩, rfl⟩
    exact ⟨δ.1, ⟨⟨W, fun c => (Pl_Qb_iff_Pl_padic.2 v).2 _ (mem_algebraicClosure_iff.1 c.2), v.1⟩, h⟩, rfl⟩
omit [T2Space Q] [IsTopologicalGroup Q] in
theorem qt_of_gh (G : IsProPCurveGroup p C k) : IsStableUnramifiedProPQuotient M C p k := ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M C p⟩
theorem image_inertia_procyclic (hp : p ≠ 2) (G : IsProPCurveGroup p C k) {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W) : ∃ y : Q, ∀ δ : ProPGrothendieck.Ge M, (∀ z, z ∈ W ↔ δ.1 z ∈ W) →
    k δ ∈ closure (Set.range fun n : ℕ => y ^ n) := by
  have := G.1.2.2.2.1
  have cg := lp_cg padicSimpson_w0
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (G.1.2.1 ▸ one_ne_zero)).transcendental
  replace ht : Transcendental (Qb p) (t : X.Ω) := (transcendental_algebraMap_iff (algebraMap M X.Ω).injective).2 ht
  obtain ⟨⟨u, hu⟩, ⟨s, h0⟩, -⟩ := cg p X hp M t t.2 ht (gm_mem_fx_of_fg G.1.1) W v
  obtain ⟨ψ, hψ⟩ : ∃ ψ : X.PointwiseFixingSubgroup M ≃* ProPGrothendieck.Ge M, ∀ a z, (ψ a).1 z = a.1 z := ⟨(algEquivMulEquivFixing X M).symm.trans (geometricGroupEquiv₂ M), fun _ _ => rfl⟩
  refine ⟨k (ψ ⟨s, h0.1⟩), fun δ hδ => mem_closure_iff.2 fun o ho m => ?_⟩
  obtain ⟨N, n, oN, ⟨e, he⟩, sN⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M (qt_of_gh G) _ (ho.preimage (continuous_const_mul (k δ))) (by simpa using m)
  obtain ⟨L, l, c, hL⟩ := exists_curve_field_of_open_subgroup G.1 (N.comap k) (oN.preimage G.2.1)
  obtain ⟨d, rfl⟩ := ψ.surjective δ
  have hJ : ∀ a : X.PointwiseFixingSubgroup M, a.1 ∈ X.PointwiseFixingSubgroup L ↔ k (ψ a) ∈ N := fun a => mem_Fx_iff_forall_apply_eq.trans (Iff.trans (by simp only [hψ]; rfl) (hL (ψ a)).symm)
  obtain ⟨w, j, -, -, a3, a4⟩ := ramificationIndex_eq_index_inertia cg hp t.2 ht G.1.1 c.1 l v hu
  have dv : j ∣ p ^ e := by
    have : (X.PointwiseFixingSubgroup L ⊓ MulAction.stabilizer _ W).subgroupOf (X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ W) =
        N.comap ((k.comp ψ.toMonoidHom).comp (Subgroup.inclusion inf_le_left)) :=
      Subgroup.ext fun s => ⟨fun h => (hJ ⟨_, s.2.1⟩).1 h.1, fun h => ⟨(hJ ⟨_, s.2.1⟩).2 h, s.2.2⟩⟩
    rw [← a3, ← he, Subgroup.relIndex, this, Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Fact.out).1 dv
  have p0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ j) := ⟨p0⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero p0)
  have sr : ∀ i : ℕ, (s ^ i) r = X.c (X.ζ j) ^ i * r := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, h0.2.2 u j r hu hr, mem_Fx_iff_forall_apply_eq.1 h0.1 (X.c _) (M.algebraMap_mem _)]
      ring
  obtain ⟨i, hi⟩ : ∃ i : ℕ, d.1 r = X.c (X.ζ j) ^ i * r := by
    by_cases r0 : r = 0
    · exact ⟨0, by simp [r0]⟩
    obtain ⟨i, -, hi⟩ := ((X.ep j).1.map_of_injective X.c.injective).eq_pow_of_pow_eq_one (ξ := d.1 r / r) (by
      rw [div_pow, ← map_pow, hr, mem_Fx_iff_forall_apply_eq.1 d.2 u hu.1, div_self (by rw [← hr]; exact pow_ne_zero _ r0)])
    exact ⟨i, by rw [hi, div_mul_cancel₀ _ r0]⟩
  have m1 := mul_mem (inv_mem (show d.1 ∈ MulAction.stabilizer _ W from smul_valuationSubring_eq_iff₂.2 fun z => by rw [← hψ, ← hδ]))
    (pow_mem (show s ∈ MulAction.stabilizer _ W from h0.2.1) i)
  have m3 : (d.1⁻¹ * s ^ i) r = r := by rw [AlgEquiv.mul_apply, sr, ← hi, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have m4 := a4 r hr _ (mul_mem (inv_mem d.2) (pow_mem h0.1 i)) m1 m3
  have m2 := sN ((hJ (d⁻¹ * ⟨s, h0.1⟩ ^ i)).1 (by rwa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]))
  rw [map_mul, map_mul, map_inv, map_inv, map_pow, map_pow, Set.mem_preimage, mul_inv_cancel_left] at m2
  exact ⟨_, m2, i, rfl⟩
theorem exists_finite_generators_inertia_images (hp : p ≠ 2) (G : IsProPCurveGroup p C k) : ∃ S : Set Q, S.Finite ∧ ∀ δ ∈ placeStabilizingElements M, ∃ y ∈ insert 1 S, ∃ u : Q,
    k δ ∈ closure (Set.range fun n : ℕ => u * y ^ n * u⁻¹) := by
  have := G.1.2.2.2.1
  have : ∀ c : ValuationSubring M, ∃ y : Q, ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → W.comap (algebraMap M _) = c → ∀ δ : ProPGrothendieck.Ge M, (∀ z, z ∈ W ↔ δ.1 z ∈ W) →
      ∃ u : Q, k δ ∈ closure (Set.range fun n : ℕ => u * y ^ n * u⁻¹) := fun c => by
    by_cases h : ∃ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.comap (algebraMap M _) = c
    · obtain ⟨V, v, rfl⟩ := h
      obtain ⟨y, hy⟩ := image_inertia_procyclic hp G v
      refine ⟨y, fun W _ e δ hδ => ?_⟩
      obtain ⟨s, m, rfl⟩ := (comap_eq_comap_iff_exists_smul_eq V W).1 e
      let a := geometricGroupEquiv₂ M ((algEquivMulEquivFixing X M).symm ⟨s, m⟩)
      have := map_mem_closure (f := fun x => k a * x * (k a)⁻¹) (t := Set.range fun n : ℕ => k a * y ^ n * (k a)⁻¹) (by fun_prop)
        (hy (a⁻¹ * δ * a) fun z => apply_mem_smul_valuationSubring_iff.symm.trans ((hδ _).trans mem_smul_valuationSubring_iff_inv_apply_mem)) (by rintro _ ⟨n, rfl⟩; exact ⟨n, rfl⟩)
      exact ⟨k a, by simpa [mul_assoc] using this⟩
    · exact ⟨1, fun W v e => (h ⟨W, v, e⟩).elim⟩
  choose y hy using this
  refine ⟨y '' C, G.1.2.2.2.2.image _, fun δ ⟨W, v, h⟩ => ?_⟩
  by_cases m : W.comap (algebraMap M _) ∈ C
  · exact ⟨_, .inr ⟨_, m, rfl⟩, hy _ W v rfl δ h⟩
  · refine ⟨1, .inl rfl, 1, subset_closure ⟨0, ?_⟩⟩
    have : δ ∈ k.ker := G.2.2.2 ▸ Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 W (Pl_Qb_iff_Pl_padic.2 v) m δ ((inertia_iff_decomposition v δ.1).2 h)
    simpa using (this : k δ = 1).symm
omit [Fact p.Prime] [IsTopologicalGroup Q] [T2Space Q] in
theorem isProPSurfaceGroup_of_surfaceSystem_top {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} (h : SurfSys p ⊤ g a b) : IsProPSurfaceGroup p (fun i => (a i).1) fun i => (b i).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun P _ _ hP α β hr => ?_⟩
  · have := congrArg (⊤ : Subgroup Q).subtype h2
    rwa [map_list_prod, List.map_ofFn] at this
  · obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := h3 P hP α β hr
    refine ⟨t.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial), ⟨t1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), funext t2, funext t3⟩,
      fun u ⟨u1, u2, u3⟩ => ?_⟩
    rw [← ht (u.comp (⊤ : Subgroup Q).subtype) ⟨u1.comp_continuous continuous_subtype_val, congrFun u2, congrFun u3⟩]
    rfl
omit [T2Space Q] in
theorem additive_map_factors_of_vanishing_on_generators [CompactSpace Q] {R : Type} [Group R] [TopologicalSpace R] [T2Space R] {V : Subgroup Q} (o : IsOpen (V : Set Q)) {q : V →* R} (c : Continuous q)
    (s : Function.Surjective q) {J : Set V} (e : q.ker = (Subgroup.closure J).topologicalClosure) {l : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair V 1 l) (z : ∀ v ∈ J, l v = 0) :
    ∃ l', NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l' ∧ ∀ v : V, l v = l' (q v) := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen o).isCompact
  let φ : V →* Multiplicative ℂ_[p] := .mk' (fun v => .ofAdd (l v)) fun a b => by simpa [← ofAdd_add] using (h.2.2.2 a a.2 b b.2).2
  have cl : Continuous fun v : V => l v := h.2.1.domRestrict
  have le : q.ker ≤ φ.ker := e ▸ Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 z) (isClosed_eq cl (continuous_const (y := 0)) :)
  let f := q.liftOfSurjective s ⟨φ, le⟩
  have hf : ∀ v, f (q v) = φ v := q.liftOfRightInverse_comp_apply _ _ _
  refine ⟨fun x => (f x).toAdd, ⟨continuousOn_const, Continuous.continuousOn ?_, rfl, fun a _ b _ => by simp⟩, fun v => by simp only [hf]; rfl⟩
  exact (c.isClosedMap.isQuotientMap c s).continuous_iff.2 (cl.congr fun v => by simp only [Function.comp, hf]; rfl)
theorem decompositionGroups_statement_holds : LF := by
  classical
  intro p _ X hp M C Q _ _ _ _ k G ab
  have := G.1.2.2.2.1
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  obtain ⟨⟨T, e, hT⟩, cof⟩ := allCurveTowerCofinalLevels_holds p Q (Qb p) X.Ω M C k G.1 (qt_of_gh G)
  replace cof := cof hp ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩ G.2.2.2 ab T e hT
  obtain ⟨S, fS, hS⟩ := exists_finite_generators_inertia_images hp G
  obtain ⟨n, y, -, hy⟩ := (fS.subset (Set.sdiff_subset (t := {1}))).fin_param
  refine ⟨n, y, fun i => (hy.le ⟨i, rfl⟩).2, fun N => ?_⟩
  obtain ⟨V, le, o, nV, R, _, _, _, _, _, _, g, a, b, q, -, -, sg, qc, qs, -, -, qk⟩ := cof N.toSubgroup N.isOpen
  obtain ⟨L, ML, cL, hL⟩ := exists_curve_field_of_open_subgroup G.1 (V.comap k) (o.preimage G.2.1)
  have := cL.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨ρ, ρc, hρ, ρs⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup ML
  have hr : ρ.range = V.comap k := le_antisymm (by
    rintro _ ⟨γ, rfl⟩
    exact (hL _).2 fun z m => (hρ γ z).trans (γ.1.commutes ⟨z, m⟩)) fun u m => ρs u ((hL u).1 m)
  have hm : ∀ γ, (k.comp ρ) γ ∈ V := fun γ => hr.le ⟨γ, rfl⟩
  obtain ⟨r, re⟩ : ∃ r : ProPGrothendieck.Ge L →* V, ∀ γ, (r γ).1 = k (ρ γ) := ⟨(k.comp ρ).codRestrict V hm, fun _ => rfl⟩
  have rc : Continuous r := continuous_induced_rng.2 ((G.2.1.comp ρc).congr fun γ => (re γ).symm)
  have rs : Function.Surjective r := fun v => by
    obtain ⟨u, e⟩ := G.2.2.1 v.1
    obtain ⟨γ, rfl⟩ := hr.ge (show k u ∈ V from e ▸ v.2)
    exact ⟨γ, Subtype.ext ((re γ).trans e)⟩
  let Y : ClosedProPSurfaceGroup p := { Q := R, g := g, a := _, b := _, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out sg.2.1, sf := isProPSurfaceGroup_of_surfaceSystem_top sg.2.2 }
  obtain ⟨q', hq⟩ : ∃ q' : Q → R, ∀ v : V, q' v = q v := ⟨fun x => if h : x ∈ V then q ⟨x, h⟩ else 1, fun v => dif_pos v.2⟩
  refine ⟨⟨⟨V, o⟩, nV⟩, L, Y, q.comp r, q', le, ⟨ML, ⟨cL, qc.comp rc, qs.comp rs, Subgroup.ext fun γ => ?_⟩,
    continuousOn_iff_continuous_domRestrict.2 (qc.congr fun v => (hq v).symm), fun u => ⟨hL u, fun u' h => ?_⟩⟩, fun l hl => ?_⟩
  · refine (level_quotient_eq_one_iff_forall_open_normal hP k G.2.2.1 ρ ρc (fun a b e => Subtype.ext (AlgEquiv.ext fun z => by rw [← hρ, e, hρ])) o hr (placeStabilizingElements M) ?_ ?_
      _ (fun v => exists_place_iff_mem_image_placeStabilizing G hT v.1) r rc re rs q qc qs qk γ).trans ?_
    · rintro δ ⟨W, v, h⟩ c
      exact ⟨(algEquivMulEquivFixing X M c.1).1 • W, Pl_smul_valuationSubring v _, fun z => mem_smul_valuationSubring_iff_inv_apply_mem.trans ((h _).trans apply_mem_smul_valuationSubring_iff.symm)⟩
    · refine fun U h1 h2 h3 h4 => G.2.2.2.le.trans (sInf_le ⟨h1, h2, h3, fun W v m δ h => h4 δ ⟨W, Pl_Qb_iff_Pl_padic.1 v, (inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) _).1 h⟩ ?_⟩)
      exact G.2.2.2.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 W v m δ h)
    · simp only [MaxProPUnramifiedKernel, Subgroup.mem_sInf, Set.mem_ofPred_eq, and_imp]
      refine forall₄_congr fun U _ _ _ => imp_congr_left ⟨fun h W v _ δ i => h δ ⟨W, Pl_Qb_iff_Pl_padic.1 v, fun z => ?_⟩, fun h δ ⟨W, v, i⟩ => ?_⟩
      · rw [hρ]
        exact (inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) _).1 i z
      · exact h W (Pl_Qb_iff_Pl_padic.2 v) (Set.notMem_empty _) δ ((inertia_iff_decomposition v _).2 fun z => by rw [← hρ]; exact i z)
  · rw [show u = ρ u' from Subtype.ext (AlgEquiv.ext fun z => by rw [hρ, h]), ← re, hq]
    rfl
  · obtain ⟨l', h1, h2⟩ := additive_map_factors_of_vanishing_on_generators o qc qs qk hl.1 fun v m => by
      obtain ⟨δ, i, e⟩ := (exists_place_iff_mem_image_placeStabilizing G hT v.1).1 m
      obtain ⟨x, hx, u, hu⟩ := hS δ i
      have cZ : IsClosed ((V : Set Q)ᶜ ∪ V ∩ l ⁻¹' {0}) :=
        o.isClosed_compl.union (hl.1.2.1.preimage_isClosed_of_isClosed (V.isClosed_of_isOpen o) isClosed_singleton)
      refine ((cZ.closure_subset_iff.2 ?_ (e ▸ hu)).resolve_left fun h => h v.2).2
      rintro _ ⟨j, rfl⟩
      refine or_iff_not_imp_left.2 fun h => ⟨not_not.1 h, ?_⟩
      by_cases x1 : x = 1
      · simpa [x1] using (hl.1.2.2.2 1 V.one_mem 1 V.one_mem).2
      · obtain ⟨i, rfl⟩ := hy.ge ⟨hx.resolve_left x1, x1⟩
        exact hl.2 i u j (not_not.1 h)
    exact ⟨l', h1, fun v m => (h2 ⟨v, m⟩).trans (congrArg l' (hq ⟨v, m⟩).symm)⟩
end ProPGrothendieck.HyperbolicCurves
