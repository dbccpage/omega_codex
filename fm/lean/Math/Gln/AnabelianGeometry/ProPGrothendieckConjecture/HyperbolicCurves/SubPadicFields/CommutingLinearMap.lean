import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.FixedTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
theorem commutator_commutator_mem_of_normal {Γ : Type} [Group Γ] {R N : Subgroup Γ} [r : R.Normal] [N.Normal] {τ : Γ} (h : ∀ v ∈ R, τ⁻¹ * v * τ * v⁻¹ ∈ N) (u : Γ) {v : Γ} (m : v ∈ R) :
    (τ * u * τ⁻¹ * u⁻¹)⁻¹ * v * (τ * u * τ⁻¹ * u⁻¹) * v⁻¹ ∈ N := by
  have e : ∀ g v : Γ, g⁻¹ * v * g * v⁻¹ ∈ N ↔ Commute (QuotientGroup.mk' N g) (QuotientGroup.mk' N v) := fun g v => by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
    simp only [map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul, commute_iff_eq, mul_one]
    rw [← mul_assoc, mul_inv_eq_iff_eq_mul, eq_comm]
  have a := (((e _ _).1 (h _ (r.conj_mem' v m u))).inv_left.conj (QuotientGroup.mk' N u))
  rw [e, mul_assoc, mul_assoc, map_mul]
  refine ((e _ _).1 (h v m)).mul_left ?_
  simpa [mul_assoc] using a
theorem continuous_commutator_mul_left {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (s u : Γ) : Continuous fun θ => θ * s * u * (θ * s)⁻¹ * u⁻¹ := by fun_prop
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
omit [CharZero K] [IsAlgClosed Ω] in
theorem exists_open_subgroup_fixing_finset (S : Finset Ω) : ∃ U : Subgroup (ProPGrothendieck.Ge L), IsOpen (U : Set (ProPGrothendieck.Ge L)) ∧ ∀ u ∈ U, ∀ x ∈ S, u.1 x = x := by
  obtain ⟨H, o, w⟩ := klO (L := L) (M := adjoin K S) ⟨S, rfl⟩
  exact ⟨H.subgroupOf _, o.preimage continuous_subtype_val, fun u m x a => w _ m x (subset_adjoin _ _ a)⟩
theorem exists_curve_over_closed_constants_bijective (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) : ∃ (M : IntermediateField (algebraicClosure K Ω) Ω) (D : _) (ρ : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge L), Cv M D ∧ (∀ z ∈ L, z ∈ M) ∧
    Continuous ρ ∧ Function.Injective ρ ∧ Function.Surjective ρ ∧ (∀ t x, (ρ t).1 x = t.1 x) ∧ ρ ⁻¹' klJ L C = klJ M D := by
  obtain ⟨t, ht⟩ := f
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨x, hxL, hx, hxa⟩ := exists_transcendental_over_algebraicClosure L d
  have hL : ∀ z ∈ L, z ∈ GeometricFunctionField L := fun z hz => subset_adjoin _ _ hz
  have et : adjoin (algebraicClosure K Ω) (t : Set Ω) = GeometricFunctionField L := by
    refine le_antisymm (adjoin.mono _ _ _ (ht ▸ subset_adjoin K _)) ?_
    have : L ≤ (adjoin (algebraicClosure K Ω) (t : Set Ω)).restrictScalars K := by
      rw [← ht, adjoin_le_iff]; exact subset_adjoin (algebraicClosure K Ω) _
    exact adjoin_le_iff.2 this
  obtain ⟨g, hg⟩ := exists_genus_of_adjoin_finset x hx t _ et (hL x hxL)
  have hb : Algebra.IsAlgebraic (GeometricFunctionField L) Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := L) _ fun a => hL _ a.2
  have hS : {V : Place (algebraicClosure K Ω) (GeometricFunctionField L) | V.1.comap (geometricFunctionFieldInclusion L) ∈ C}.Finite := by
    let _ : Algebra L (GeometricFunctionField L) := (geometricFunctionFieldInclusion L).toAlgebra
    have : IsScalarTower L (GeometricFunctionField L) Ω := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic L (GeometricFunctionField L) := .tower_bot_of_injective (A := Ω) (algebraMap (GeometricFunctionField L) Ω).injective
    exact finite_places_comap_mem hg C c
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (L := L) (C := C) (M := GeometricFunctionField L) (fun x => ⟨(·.restrictScalars K), (·.tower_top _)⟩) (geometricFunctionFieldInclusion L) fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s (geometricGroup_apply_eq_of_mem_constantExtension L s)
  refine ⟨GeometricFunctionField L, _, ρ, ⟨⟨t, et⟩, by rw [← d, klT, klT, ← trdeg_add_eq K (algebraicClosure K Ω), trdeg_eq_zero (R := K), zero_add],
    eq_bot_of_isAlgClosed_of_isAlgebraic _, hb, hS.image Subtype.val⟩, hL, r1, r2, r5, r0, r3.trans (Set.ext fun s => exists_congr fun V => and_congr_right fun v => and_congr_left' (not_congr ⟨fun m => ?_, ?_⟩))⟩
  · exact ⟨⟨V.comap (algebraMap (GeometricFunctionField L) Ω), fun c => v.2 _ (isAlgebraic_algebraMap c), fun e => v.1
      (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField L) V fun a => (show a ∈ V.comap (algebraMap (GeometricFunctionField L) Ω) from e ▸ trivial))⟩, m, rfl⟩
  · rintro ⟨W, m, e⟩
    rw [← e]; exact m
theorem fixes_curve_of_commutes_open_subgroup (hp : p ≠ 2) (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite)
    (n : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) (φ : Ω ≃+* Ω) (hφ : ∀ x, IsAlgebraic K x → φ x = x) (S : Finset Ω)
    (H : ∀ u : ProPGrothendieck.Ge L, (∀ x ∈ S, u.1 x = x) → ∃ w : ProPGrothendieck.Ge L, (∀ x, u.1 (φ x) = φ (w.1 x)) ∧ w * u⁻¹ ∈ NuS L C {p}) : ∀ z ∈ L, φ z = z := by
  obtain ⟨ι⟩ := ι
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨M, D, ρ, cv, hL, r1, r2, r5, r0, r3⟩ := exists_curve_over_closed_constants_bijective f d c
  have := cv.2.2.2.1
  have := compactSpace_Ge L
  have := compactSpace_Ge M
  rw [klE] at n H
  have : (primeSetResidualKernel {p} (klJ L C)).Normal := ⟨fun x u g => Subgroup.mem_sInf.2 fun U v => v.1.1 _ (Subgroup.mem_sInf.1 u U v) g⟩
  obtain ⟨G, _, _, _, _, j, j1, j2, j3⟩ := mvQ this (by rw [primeSetResidualKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have k : (j.comp ρ).ker = MaxProPUnramifiedKernel M D p := (klP (L := M) (C := D) p).symm ▸ (SetLike.ext fun t => (SetLike.ext_iff.1 j3 (ρ t)).trans ⟨klB ρ r1 r2
    (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩ : (j.comp ρ).ker = primeSetResidualKernel {p} (klJ _ D))
  have e : ∀ x y, x * y⁻¹ ∈ primeSetResidualKernel {p} (klJ L C) ↔ j x = j y := fun x y => by simp [← j3, mul_inv_eq_iff_eq_mul]
  obtain ⟨U, o, w⟩ := exists_open_subgroup_fixing_finset (L := M) S
  refine fun z hz => fixes_tower_of_commutes_open_subgroup hp (ι.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom) ⟨cv, j1.comp r1, j2.comp r5, k⟩
    (let ⟨x, y, u⟩ := n; ⟨j x, j y, fun a => u ((e _ _).2 (by rw [map_mul, map_mul, a, map_inv, mul_inv_cancel_right]))⟩)
    (.ofRingEquiv (f := φ) fun c => hφ _ (mem_algebraicClosure_iff.1 c.2)) U o (fun u m => ?_) z fun u _ => u.1.commutes ⟨z, hL z hz⟩
  obtain ⟨v, w1, w2⟩ := H (ρ u) fun x o => (r0 u x).trans (w u m x o)
  obtain ⟨v, rfl⟩ := r5 v
  exact ⟨v, fun x => (r0 u _).symm.trans ((w1 x).trans (congrArg φ (r0 v x))), (e _ _).1 w2⟩
theorem commuting_linear_map_of_lemmas (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (fg : FiniteImageActsLinearly) : IL' := by
  classical
  intro p _ P K Ω _ _ _ _ _ L _ C hp pP g f d c n iu
  by_contra no
  push Not at no
  have ι := (gs p K K g).1
  have := hs_gal L
  have := Ge_normal₃ L
  have b := no L le_rfl f fun s _ x m => s.1.commutes ⟨x, m⟩
  rw [show valuationSubringsOver le_rfl C = C from Set.ext fun W => iff_of_eq (congrArg (· ∈ C) (ValuationSubring.ext _ _ fun _ => Iff.rfl)), HasInfiniteOuterImage₂] at b
  push Not at b
  obtain ⟨U, b⟩ := b
  obtain ⟨s, sU, iu⟩ := iu U
  obtain ⟨t, tG, b⟩ := b s sU
  generalize hs : t * s = s0 at b
  obtain ⟨-, nN, cN, -⟩ := kl_main p P K Ω L L le_rfl C _ f f d c rfl
  generalize hN : (NuS L C P).map (ProPGrothendieck.Ge L).subtype = N at iu nN cN
  let A : Finset (fixedField N) → Set (Ω ≃ₐ[L] Ω) := fun S => {θ | θ ∈ ProPGrothendieck.Ge L ∧ ∀ u ∈ ProPGrothendieck.Ge L, ∀ x ∈ S, (θ * s0 * u * (θ * s0)⁻¹ * u⁻¹) x = x}
  have cl : ∀ S, IsClosed (A S) := fun S => (isClosed_Ge L).inter (show IsClosed {θ : Ω ≃ₐ[L] Ω | ∀ u ∈ ProPGrothendieck.Ge L, ∀ x ∈ S, (θ * s0 * u * (θ * s0)⁻¹ * u⁻¹) x = x} by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact ((MulAction.stabilizer (Ω ≃ₐ[L] Ω) x.1).isClosed_of_isOpen (isOpen_stabilizer_algEquiv L x.1)).preimage (continuous_commutator_mul_left s0 u))
  suffices ne : ∀ S, (A S).Nonempty by
    obtain ⟨θ, hθ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A (fun S T => ⟨S ∪ T, fun _ h => ⟨h.1, fun u m x o => h.2 u m x (Finset.mem_union_left _ o)⟩,
      fun _ h => ⟨h.1, fun u m x o => h.2 u m x (Finset.mem_union_right _ o)⟩⟩) ne (fun S => (cl S).isCompact) cl
    obtain ⟨u, m, o⟩ := iu _ (mul_mem (Set.mem_iInter.1 hθ ∅).1 tG)
    rw [mul_assoc θ, hs] at o
    exact o ((InfiniteGalois.fixingSubgroup_fixedField ⟨N, cN⟩).le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      (Set.mem_iInter.1 hθ {⟨x, hx⟩}).2 u m _ (Finset.mem_singleton_self _)))
  intro S
  have fO : (⋃ x ∈ S, Set.range fun σ : Ω ≃ₐ[L] Ω => σ x.1).Finite := S.finite_toSet.biUnion fun x _ => ((minpoly L x.1).rootSet_finite Ω).subset (by
    rintro _ ⟨σ, rfl⟩
    exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩)
  obtain ⟨M, h, fM, sM, st, fx⟩ : ∃ M : IntermediateField K Ω, L ≤ M ∧ M.FG ∧ (∀ x ∈ S, x.1 ∈ M) ∧ (∀ σ : Ω ≃ₐ[L] Ω, ∀ x ∈ M, σ x ∈ M) ∧ ∀ s ∈ NuS L C P, ∀ x ∈ M, s.1 x = x := by
    have o : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x.1 ∈ L ⊔ adjoin K fO.toFinset := fun σ x m =>
      (le_sup_right : adjoin K _ ≤ _) (subset_adjoin _ _ (fO.mem_toFinset.2 (Set.mem_biUnion m ⟨σ, rfl⟩)))
    have w : ∀ (σ : Ω ≃ₐ[L] Ω) (T : IntermediateField K Ω), L ≤ T → (∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x.1 ∈ T) → ∀ x ∈ L ⊔ adjoin K fO.toFinset, σ x ∈ T := fun σ T a b =>
      (sup_le (fun z hz => show σ z ∈ T from (σ.commutes ⟨z, hz⟩).symm ▸ a hz) (adjoin_le_iff.2 fun z hz => by
        obtain ⟨x, m, τ, rfl⟩ := Set.mem_iUnion₂.1 (fO.mem_toFinset.1 hz)
        exact b (σ * τ) x m) : _ ≤ T.comap (σ.restrictScalars K).toAlgHom)
    refine ⟨_, le_sup_left, fg_sup f ⟨_, rfl⟩, o 1, fun σ => w σ _ le_sup_left o, fun s m x hx => (mem_fixedField_iff _ x).1
      (w 1 ((fixedField N).restrictScalars K) (fun z hz => (fixedField N).algebraMap_mem ⟨z, hz⟩) (fun σ y _ => (mem_fixedField_iff _ _).2 fun u hu => ?_) x hx) _ (hN ▸ ⟨s, m, rfl⟩)⟩
    exact σ.symm_apply_eq.1 ((mem_fixedField_iff _ _).1 y.2 (σ⁻¹ * u * σ) (nN.conj_mem' u hu σ))
  have := hs_alg h
  have dM : Algebra.trdeg K M = 1 := by rw [hs_tr, ← hs_tr L, d]
  obtain ⟨cM, -, -, dn, -⟩ := kl_main p {p} K Ω L M h C (valuationSubringsOver h C) f fM d c rfl
  have nM := (sm p P K Ω L C hp pP g f d c n M h _ fM le_rfl cM).1
  obtain ⟨y, yL, hy, -⟩ := exists_transcendental_over_algebraicClosure L d
  obtain ⟨θ, θ1, θ2⟩ := fg p {p} K Ω M _ hp rfl g fM dM cM nM (no M h fM fx) (s0.restrictScalars K) ⟨y, h yL, fun a => hy (a.tower_top _), s0.commutes ⟨y, yL⟩⟩
    (fun x => ⟨fun m => by simpa using st s0⁻¹ _ m, st s0 x⟩) fun V => iff_of_eq (congrArg (· ∈ C) (comap_algEquiv_comap_algebraMap_eq L V s0).symm)
  let ρ : ProPGrothendieck.Ge M →* (Ω ≃ₐ[L] Ω) := (hsC (M1 := L) (M2 := M) 1 h).comp (ProPGrothendieck.Ge M).subtype
  have ρG : ∀ u, ρ u ∈ ProPGrothendieck.Ge L := fun u => (hs_mem _).2 ((hs_mem _).1 u.2)
  have ρr : ∀ u ∈ ProPGrothendieck.Ge L, (∀ x ∈ M, u x = x) → u ∈ ρ.range := fun u a b => ⟨⟨hsU u b, (hs_mem _).2 ((hs_mem u).1 a)⟩, rfl⟩
  have ρi : Function.Injective ρ := fun u v e => Subtype.ext (AlgEquiv.ext (AlgEquiv.ext_iff.1 e :))
  have θL : ∀ z ∈ L, θ z = z := by
    obtain ⟨T, rfl⟩ := fM
    refine fixes_curve_of_commutes_open_subgroup hp ι f d c n θ.toRingEquiv θ1 T fun ⟨u, m⟩ o => ?_
    obtain ⟨u, rfl⟩ := ρr u m (hs_fix u o)
    obtain ⟨_, w, w1, -, w2⟩ := θ2 u
    obtain ⟨v, v1, v2⟩ := b _ (ρG w)
    refine ⟨⟨_, (Ge_normal₃ L).conj_mem _ (ρG w) s0⟩, fun x => (congrArg (fun y => u.1 (θ y)) (s0.apply_symm_apply x).symm).trans (w1 (s0.symm x)).2, ?_⟩
    convert mul_mem v1 ((dn _ ⟨_, ρG (w * u⁻¹)⟩ fun _ => rfl).1 w2) using 1
    refine Subtype.ext ?_
    change s0 * ρ w * s0⁻¹ * (ρ u)⁻¹ = (ProPGrothendieck.Ge L).subtype v * ρ (w * u⁻¹)
    rw [v2, map_mul, map_inv]; group
  let θ' : Ω ≃ₐ[L] Ω := .ofRingEquiv (f := θ.toRingEquiv) fun z => θL z z.2
  have n1 : ρ.range.Normal := ⟨by
    rintro _ ⟨u, rfl⟩ σ
    exact ρr _ ((Ge_normal₃ L).conj_mem _ (ρG u) σ) fun x m => (congrArg σ (u.1.commutes ⟨_, st σ⁻¹ x m⟩)).trans (σ.apply_symm_apply x)⟩
  have n2 : ((NuS M (valuationSubringsOver h C) {p}).map ρ).Normal := ⟨by
    rintro _ ⟨u, m, rfl⟩ σ
    obtain ⟨v, v1, v2⟩ := hsN_conj_of_maps_to (P := {p}) (C := C) h h σ⁻¹ (st σ⁻¹) (t := ρ u) ⟨u, m, fun _ => rfl⟩
    exact ⟨v, v1, AlgEquiv.ext fun x => (v2 x).symm⟩⟩
  refine ⟨θ', (hs_mem _).2 θ1, fun u m x o => fixes_curve_of_commutes_open_subgroup hp ι fM dM cM nM (θ' * s0 * u * (θ' * s0)⁻¹ * u⁻¹).toRingEquiv
    ((hs_mem _).1 (mul_mem ((Ge_normal₃ L).conj_mem _ m _) (inv_mem m))) ∅ (fun v _ => ?_) _ (sM x o)⟩
  have q := commutator_commutator_mem_of_normal (R := ρ.range) (N := (NuS M (valuationSubringsOver h C) {p}).map ρ) (τ := θ' * s0) (by
    rintro _ ⟨v, rfl⟩
    obtain ⟨_, w, w1, -, w2⟩ := θ2 v
    refine ⟨_, w2, ?_⟩
    rw [map_mul, map_inv, mul_left_inj, mul_assoc, eq_inv_mul_iff_mul_eq]
    exact AlgEquiv.ext fun x => (w1 x).2.symm) u ⟨v, rfl⟩
  generalize θ' * s0 * u * (θ' * s0)⁻¹ * u⁻¹ = e at q
  obtain ⟨w, hw⟩ := n1.conj_mem' _ ⟨v, rfl⟩ e
  rw [← hw, ← map_inv, ← map_mul, Subgroup.mem_map_iff_mem ρi] at q
  exact ⟨w, fun x => e.symm_apply_eq.1 (DFunLike.congr_fun hw x).symm, q⟩
end ProPGrothendieck.HyperbolicCurves
