import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace

noncomputable section
namespace ProPGrothendieck.SO.S
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SO.G Filter Topology Matrix IntermediateField
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem exists_finset_fixing_mem_map_inf_openSubgroup {F Ω E : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {ϖ : E →* (Ω ≃ₐ[F] Ω)} (c : Continuous ϖ) {D : Subgroup E} (o : IsClosed (D : Set E)) {G}
    (i : (D.map ϖ).relIndex G ≠ 0) (U : OpenSubgroup E) : ∃ T : Finset Ω, ∀ g ∈ G, (∀ x ∈ T, g x = x) → g ∈ (D ⊓ U.toSubgroup).map ϖ := by
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
  have : (((D ⊓ U.toSubgroup).map ϖ).subgroupOf G).FiniteIndex := ⟨Subgroup.relIndex_ne_zero_trans (ne_zero_of_dvd_ne_zero (ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero
    (Subgroup.index_map_dvd (U.toSubgroup.subgroupOf D) (ϖ.subgroupMap_surjective D))) (Subgroup.index_dvd_of_le (by rintro _ ⟨d, m, rfl⟩; exact ⟨d, ⟨d.2, m⟩, rfl⟩))) i⟩
  obtain ⟨W, w, k⟩ := (mem_nhds_subtype _ _ _).1 ((Subgroup.isOpen_of_isClosed_of_finiteIndex (((D ⊓ U.toSubgroup).map ϖ).subgroupOf G)
    (((o.inter U.isClosed).isCompact.image c).isClosed.preimage continuous_subtype_val)).mem_nhds (one_mem _))
  obtain ⟨L, d, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 w
  obtain ⟨A, rfl⟩ := L.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
  exact ⟨A, fun g m a => k (a := ⟨g, m⟩) (h ((mem_fixingSubgroup_adjoin_iff _ _).2 a))⟩
theorem exists_pow_mem_Fx_of_finite {X : ClosedCurveField p} {T : Set X.Ω} (f : T.Finite) {s : X.Au} (h : ∀ i : ℕ, ∀ x ∈ T, (s ^ i) x ∈ T) : ∃ N ≠ 0, s ^ N ∈ X.PointwiseFixingSubgroup T := by
  have := f.to_subtype
  obtain ⟨i, j, o, w⟩ := Finite.exists_ne_map_eq_of_infinite fun i (x : T) => (⟨_, h i x x.2⟩ : T)
  wlog t : i < j generalizing i j
  · exact this j i o.symm w.symm (o.lt_or_gt.resolve_left t)
  exact ⟨j - i, by omega, mem_Fx_iff_forall_apply_eq.2 fun x m => (s ^ i).injective (by rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' t.le]; exact (congrArg Subtype.val (congrFun w ⟨x, m⟩)).symm)⟩
theorem exists_algEquiv_comp_eq_ringEquiv {M K F : Type} [Field M] [Field K] [Algebra M K] [IsAlgClosed K] [Algebra.IsAlgebraic M K] [Field F] (J : K →+* F) (s : F ≃+* F) (h : ∀ c, s (J (algebraMap M K c)) = J (algebraMap M K c)) :
    ∃ g : K ≃ₐ[M] K, ∀ z, J (g z) = s (J z) := by
  let _ := J.toAlgebra
  let _ := (J.comp (algebraMap M K)).toAlgebra
  have : IsScalarTower M K F := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure M K := ⟨inferInstance, inferInstance⟩
  exact ⟨_, (AlgEquiv.ofRingEquiv (R := M) (f := s) h).restrictNormal_commutes K⟩
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {A : Finset Ω} [al : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
theorem exists_constant_extension_compatible (td : Algebra.trdeg K Ω = 1) (ι : algebraicClosure K Ω →+* Qb p) (fd : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c)))) :
    ∃ (X : ClosedCurveField p) (θ : Ω →+* X.Ω) (S : Set X.Ω), ∃ t ∈ A, Transcendental (Qb p) (θ t) ∧ (∀ c, θ c.1 = X.c (ι c)) ∧ S.Finite ∧ θ t ∈ S ∧ (∀ s ∈ X.PointwiseFixingSubgroup S, ∃ g : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω, ∀ z, θ (g z) = s (θ z)) ∧
      ∀ g ∈ Ge (adjoin K (A : Set Ω)), ∃ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃, ∀ z, θ (g z) = s (θ z) := by
  obtain ⟨t, tA, tr⟩ : ∃ t ∈ A, Transcendental K t := by
    by_contra! h
    have := isAlgebraic_adjoin (K := K) (S := (A : Set Ω)) fun x m => (not_not.1 (h x m)).isIntegral
    have := Algebra.IsAlgebraic.trans K (adjoin K (A : Set Ω)) Ω
    exact zero_ne_one (trdeg_eq_zero.symm.trans td)
  let k := algebraicClosure K Ω
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k := ι.charZero
  have tk : Transcendental k t := tr.extendScalars k
  have ak := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (by rw [← td, ← trdeg_add_eq K k (A := Ω), trdeg_eq_zero (R := K), zero_add]) t tk
  obtain ⟨X, u, tu⟩ : ∃ (X : ClosedCurveField p) (u : X.Ω), Transcendental (Qb p) u := by
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
    have hd : Algebra.trdeg (Qb p) (AlgebraicClosure (RatFunc (Qb p))) = 1 := by
      rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]; simp
    exact ⟨{ Ω := _, ζ := ζ, ep := hζ, dim := hd },
      _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
  obtain ⟨θ, θ1, rfl⟩ : ∃ θ : Ω →+* X.Ω, (∀ c, θ c.1 = X.c (ι c)) ∧ θ t = u := by
    let _ := (X.c.comp ι).toAlgebra
    have uk : Transcendental k u := fun o => tu (o.ringHom_of_comp_eq ι (RingHom.id _) ι.injective rfl)
    let e := (RatFunc.algEquivOfTranscendental t tk).symm.trans (RatFunc.algEquivOfTranscendental u uk)
    let _ := (k⟮u⟯.val.comp e.toAlgHom).toRingHom.toAlgebra
    have : Module.IsTorsionFree k⟮t⟯ Ω := DivisionSemiring.to_moduleIsTorsionFree
    have : Module.IsTorsionFree k⟮t⟯ X.Ω := DivisionSemiring.to_moduleIsTorsionFree
    let φ : Ω →ₐ[k⟮t⟯] X.Ω := IsAlgClosed.lift
    exact ⟨φ, fun c => (φ.commutes (algebraMap k _ c)).trans (congrArg Subtype.val (e.commutes c)), (φ.commutes (AdjoinSimple.gen k t)).trans (show (e _).1 = u by simp [e])⟩
  obtain ⟨C, hC⟩ : (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))).FG := essFiniteType_iff.1 inferInstance
  refine ⟨X, θ, θ '' A ∪ X.c '' C, t, tA, tu, θ1, (A.finite_toSet.image _).union (C.finite_toSet.image _), .inl ⟨t, tA, rfl⟩, fun s m => ?_, fun g m => ?_⟩
  · refine exists_algEquiv_comp_eq_ringEquiv θ s.toRingEquiv fun z => show s (θ z.1) = θ z.1 from ?_
    obtain ⟨z, o⟩ := z
    induction o using adjoin_induction with
    | mem y h => exact mem_Fx_iff_forall_apply_eq.1 m _ (.inl ⟨y, h, rfl⟩)
    | algebraMap a => exact (θ1 (algebraMap K k a)).symm ▸ (c_res_eq_apply_c s _).symm.trans (congrArg X.c ((mem_fixingSubgroup_adjoin_iff _ _).2 (fun x o => X.c.injective ((c_res_eq_apply_c s x).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨x, o, rfl⟩))))
        ⟨_, hC.ge (subset_adjoin _ _ ⟨a, rfl⟩)⟩))
    | add x y _ _ a b => simp only [map_add, a, b]
    | inv x _ a => simp only [map_inv₀, a]
    | mul x y _ _ a b => simp only [map_mul, a, b]
  · have := MarkedLine.isAlgebraic_over_simple_adjoin X.dim tu
    have : Algebra.IsAlgebraic (adjoin (Qb p) (θ '' k⟮t⟯)) X.Ω := ⟨fun a => (this.1 a).ringHom_of_comp_eq (inclusion (adjoin_simple_le_iff.2 (subset_adjoin _ _ (Set.mem_image_of_mem θ (mem_adjoin_simple_self k t))))).toRingHom (RingHom.id _) (RingHom.injective _) rfl⟩
    obtain ⟨u, h⟩ := AbsoluteGenusZero.exists_algEquiv_extending ι θ θ1 k⟮t⟯ _ rfl t ak tu (.ofRingEquiv (f := g.toRingEquiv) fun z => (mem_fixingSubgroup_adjoin_iff {t} (.ofRingEquiv (R := k) (f := g.toRingEquiv) fun c => m ⟨c.1, mem_algebraicClosure_iff.1 c.2⟩)).2
      (by rintro _ rfl; exact g.commutes ⟨_, subset_adjoin _ _ tA⟩) z)
    exact ⟨(u.restrictScalars (Qb p)).restrictScalars ℚ_[p], mem_Fx_iff_forall_apply_eq.2 (by rintro _ ⟨a, rfl⟩; exact u.commutes (algebraMap (Qb p) _ a)), h⟩
omit [CharZero K] [IsAlgClosed Ω] al in
theorem ie_of_valuation_sub_lt_one {L : Type} [Field L] (θ : Ω →+* L) (V : ValuationSubring L) (a : ∀ c : K, θ (algebraMap _ _ c) ∈ V) (b : ∀ x ∈ A, θ x ∈ V) {g} (h : ∀ z, θ z ∈ V → V.valuation (θ (g z) - θ z) < 1) : IsInertiaAtClosedPoint A (K := K) g := by
  have r : ∀ x ∈ Algebra.adjoin K (A : Set Ω), θ x ∈ V := fun x o => Algebra.adjoin_induction b a (fun _ _ _ _ u v => map_add θ _ _ ▸ add_mem u v) (fun _ _ _ _ u v => map_mul θ _ _ ▸ mul_mem u v) o
  have i : ∀ y : integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, θ y ∈ V := fun y => (IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq (T := V)
    ((θ.comp (algebraMap _ Ω)).codRestrict V fun x => r x.1 x.2) θ rfl y.2)).elim fun v e => e ▸ v.2
  obtain ⟨m, m1, m2⟩ := Ideal.exists_le_maximal ((IsLocalRing.maximalIdeal V).comap ((θ.comp (algebraMap _ Ω)).codRestrict V i)) (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top)
  exact ⟨m, m1, fun y z e => m2 ((V.valuation_lt_one_iff _).2 (show V.valuation (θ (z.1 - y.1)) < 1 by rw [map_sub, e]; exact h _ (i y)))⟩
end ProPGrothendieck.SO.S
