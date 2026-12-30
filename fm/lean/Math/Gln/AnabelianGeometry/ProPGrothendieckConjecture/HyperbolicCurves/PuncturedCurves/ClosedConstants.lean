import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.BaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.BaseChange.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.CurvesBelowTowersStatements
section
variable {K Ω Ω' : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
  {C : Set (ValuationSubring L)} {F : IntermediateField K Ω} {J : Ω →+* Ω'} {M : IntermediateField F Ω'} {D : Set (ValuationSubring M)} {p : ℕ} [Fact p.Prime]
theorem fixes_curve_of_trivial_on_filled_group (bc : GroupInvariantUnderConstantChange) (ub : UB') (p2 : p ≠ 2) (i : Ω →+* PadicAlgCl p) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite)
    (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) (h : IsGenericPuncture L C F J M D) (θ : Ω' ≃ₐ[Ω] Ω')
    (H : ∀ u : ProPGrothendieck.Ge M, ∃ a b : ProPGrothendieck.Ge L, (∀ z, u.1 (J z) = J (a.1 z)) ∧ (∀ z, u.1 (θ (J z)) = θ (J (b.1 z))) ∧ b * a⁻¹ ∈ NuS L C {p}) : ∀ z ∈ L, θ (J z) = J z := by
  classical
  let k := algebraicClosure K Ω
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨E, ρ, cv, r1, r2, r0, r3⟩ := exists_curve_over_closed_constants (p := p) f d c
  obtain ⟨G, _, _, _, _, q, q1, q2, q3⟩ := mvQ (nuS_normal₂ (C := C) {p}) (by rw [NuS, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have hJ : ∀ c : k, J (algebraMap k Ω c) = algebraMap Ω Ω' (algebraMap k Ω c) := fun c => h.2.1 _ (mem_algebraicClosure_iff.1 c.2)
  obtain ⟨d', x, xL, hx⟩ := isGenericPuncture_trdeg_and_transcendental h
  have := cv.2.2.2.1
  obtain ⟨N, e⟩ : ∃ N, adjoin Ω (J '' GeometricFunctionField L) = N := ⟨_, rfl⟩
  let j : GeometricFunctionField L →+* N := (J.comp (algebraMap _ Ω)).codRestrict N fun z => e ▸ subset_adjoin _ _ ⟨z, z.2, rfl⟩
  obtain ⟨t1, t2⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d' N (j (geometricFunctionFieldInclusion L ⟨x, xL⟩)).2 hx
  have fg : N.FG := by
    obtain ⟨S, hS⟩ := cv.1
    refine ⟨S.image J, e ▸ le_antisymm (adjoin.mono _ _ _ (by rw [Finset.coe_image]; exact Set.image_mono (hS ▸ subset_adjoin _ _))) (adjoin_le_iff.2 ?_)⟩
    rintro _ ⟨z, m, rfl⟩
    exact (hS.ge.trans (adjoin_le_iff.2 fun z m => subset_adjoin Ω _ (Finset.mem_image_of_mem J m)) :
      _ ≤ ((adjoin Ω (S.image J : Set Ω')).toSubfield.comap J).toIntermediateField fun c => show J _ ∈ adjoin _ _ from hJ c ▸ IntermediateField.algebraMap_mem _ _) m
  let C' := ⋃ A ∈ E, {W : ValuationSubring N | (∀ a, algebraMap Ω N a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A}
  obtain ⟨l, l1, l2⟩ := bc p k Ω G (GeometricFunctionField L) E (q.comp ρ) p2 ⟨i.comp (algebraMap k Ω)⟩ ⟨cv, q1.comp r1, q2.comp r2, SetLike.ext fun s => by rw [r3, ← q3]; rfl⟩ Ω Ω' (algebraMap k Ω) J N C' ⟨i⟩ hJ e.symm
    ⟨fg, t1, eq_bot_of_isAlgClosed_of_isAlgebraic _, t2, cv.2.2.2.2.biUnion fun A _ => by
      rcases Set.eq_empty_or_nonempty {W : ValuationSubring N | (∀ a, algebraMap Ω N a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A} with q | ⟨W, a, rfl, z, n⟩
      · rw [q]; exact Set.finite_empty
      refine (NodalFibres.finite_poles_of_nonconstant d' fg (j z) fun o => n ?_).subset fun W' ⟨a', b, _⟩ => ⟨a', fun o => n (b ▸ o)⟩
      obtain ⟨c, hc⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ o
      show j z ∈ W
      exact (Subtype.ext hc : algebraMap Ω N c = j z) ▸ a c⟩ fun V v => by
      refine ⟨fun m => ?_, fun ⟨a, b⟩ => Set.mem_biUnion b ⟨fun a => v.2 _ (isAlgebraic_algebraMap a), rfl, not_forall.1 fun o => a (valuationSubring_eq_top_of_isAlgebraic (V.comap J) o)⟩⟩
      obtain ⟨A, a, -, rfl, z, n⟩ := Set.mem_iUnion₂.1 m
      exact ⟨fun t => n (t.ge (ValuationSubring.mem_top z.1) :), a⟩
  have l3 : ∀ (u : ProPGrothendieck.Ge N) (a : ProPGrothendieck.Ge L), (∀ z, u.1 (J z) = J (a.1 z)) → l u = q a := fun u a o => by
    obtain ⟨v, v1, v2⟩ := l2 u
    exact v2.symm.trans (congrArg q (Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [r0, ← v1, o]))))
  refine fun z m => ub p Ω Ω' G N C' l p2 ⟨i⟩ l1 (let ⟨x, y, h⟩ := na; ⟨q x, q y, fun e => h (by simp [← q3, e])⟩) N l θ 1 fg (fun u => ?_) (fun u => ⟨u, fun _ => rfl, rfl⟩) _
    fun u _ => u.1.commutes (j (geometricFunctionFieldInclusion L ⟨z, m⟩))
  obtain ⟨u', e'⟩ := exists_geometric_eq_of_genericPuncture h u.1.toRingEquiv (fun c => u.1.commutes (algebraMap Ω N c)) fun z m => u.1.commutes (j (geometricFunctionFieldInclusion L ⟨z, m⟩))
  obtain ⟨a, b, a1, a2, a3⟩ := H u'
  simp only [e'] at a1 a2
  let w := (θ.trans (u.1.restrictScalars Ω)).trans θ.symm
  have w1 : ∀ z, w (J z) = J (b.1 z) := fun z => θ.symm_apply_eq.2 (a2 z)
  let v : ProPGrothendieck.Ge N := ⟨.ofRingEquiv (f := w.toRingEquiv) fun y => ringHom_eq_on_adjoin (K := Ω) (S := J '' GeometricFunctionField L) (f := w) (g := .id _) w.commutes
    (fun _ ⟨z, m, o⟩ => o ▸ (w1 z).trans (congrArg J (geometricGroup_apply_eq_of_mem_constantExtension L b z m))) y.1 (e.ge y.2), AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed N _⟩
  refine ⟨v, fun _ => (θ.apply_symm_apply _).symm, ?_⟩
  rw [l3 v b w1, l3 u a a1]
  rwa [← q3, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at a3
theorem gs_of_algebraic_isAlgClosed {K A : Type} [Field K] [CharZero K] [Field A] [Algebra K A] [Algebra.IsAlgebraic K A] (a : IsAlgClosed A) (g : IsGaloisOverSubPadic p K) : IsGaloisOverSubPadic p A := by
  obtain ⟨k, _, _, _, sp⟩ := g
  let _ : Algebra k A := ((algebraMap K _).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K A := .of_algebraMap_eq fun _ => rfl
  have : CharZero k := (algebraMap k K).charZero
  have : IsAlgClosure k A := ⟨a, .trans k K _⟩
  exact ⟨k, _, _, inferInstance, sp⟩
omit [Algebra.IsAlgebraic L Ω] in
theorem exists_closed_constants_isGaloisOverSubPadic (gs : SubPadicGaloisFieldClass) (g : IsGaloisOverSubPadic p K) (f : L.FG) : ∃ F : IntermediateField K Ω, L ≤ F ∧ (∀ x, IsAlgebraic K x → x ∈ F) ∧ (∀ a : ProPGrothendieck.Ge L, ∀ x ∈ F, a.1 x = x) ∧ IsGaloisOverSubPadic p F := by
  obtain ⟨t, ht⟩ := f
  exact ⟨(GeometricFunctionField L).restrictScalars K, subset_adjoin (algebraicClosure K Ω) _, fun x o => (GeometricFunctionField L).algebraMap_mem ⟨x, mem_algebraicClosure_iff.2 o⟩, geometricGroup_apply_eq_of_mem_constantExtension L,
    (gs p (algebraicClosure K Ω) (GeometricFunctionField L) (gs_of_algebraic_isAlgClosed (IsAlgClosure.isAlgClosed K) g)).2 (fg_top_iff.2 (essFiniteType_iff.2 ⟨t, adjoin_algebraicClosure_eq ht⟩))⟩
end
theorem trivialActionOnGenericPuncture_of_commutant (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (cf : ProPGrothendieck.HyperbolicCurves.TrivialActionPreservesCusps) (bc : ProPGrothendieck.HyperbolicCurves.GroupInvariantUnderConstantChange) (ubp : ProPGrothendieck.HyperbolicCurves.UB') (u0 : ProPGrothendieck.HyperbolicCurves.U0) (u4 : ProPGrothendieck.HyperbolicCurves.U4) (u2 : ProPGrothendieck.HyperbolicCurves.U2) (xz : ProPGrothendieck.HyperbolicCurves.CommutantOfInfiniteImageLinear) : ProPGrothendieck.HyperbolicCurves.TrivialActionOnGenericPuncture := by
  intro p _ P K Ω _ _ _ _ _ L _ C p2 pP g f d c na hP Ω' _ _ _ F' J M' D' h' s sa
  obtain ⟨F, le, kF, fF, gF⟩ := exists_closed_constants_isGaloisOverSubPadic gs g f
  obtain ⟨M, D, h⟩ := exists_isGenericPuncture_of_le f c h' le
  suffices t : LiftActsTrivially P L F J M D s from t.imp fun τ t => ⟨t.1, t.2.1, actsTriviallyOnProGroup_of_genericPuncture h h' t.2.2⟩
  obtain ⟨fM, -, naM, ne, r, -, r1, r2⟩ := u4 p P K Ω L C p2 pP g f d c na hP Ω' F J M D h
  have v2 := u2 p P K Ω L C p2 pP g f d c na hP Ω' F J M D h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := h.2.2.2.2.1
  have := hs_alg le
  have mono : NuS L C P ≤ NuS L C {p} := sInf_le_sInf fun U u => ⟨u.1, u.2.1, fun q a b => u.2.2.1 q a b ▸ pP, u.2.2.2⟩
  have jM : ∀ (u : Ω' ≃ₐ[M] Ω'), ∀ z ∈ L, u (J z) = J z := fun u z m => u.commutes ⟨_, h.2.2.1.ge (subset_adjoin _ _ ⟨z, m, rfl⟩)⟩
  obtain ⟨R, R1, R2⟩ : ∃ R : (Ω' ≃ₐ[M] Ω') →* ProPGrothendieck.Ge L, Continuous R ∧ ∀ u z, u (algebraMap Ω Ω' z) = algebraMap Ω Ω' ((R u).1 z) := by
    obtain ⟨R, R1, R2⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom (M := L) (M' := M) ((algebraMap F M).comp (inclusion le : L →+* F)) (algebraMap Ω Ω') fun _ => rfl
    exact ⟨R.codRestrict _ fun u => (hs_mem _).2 fun x o => (algebraMap Ω Ω').injective ((R2 u x).trans (u.commutes (algebraMap F M ⟨x, kF x o⟩))),
      R1.subtype_mk _, fun u z => (R2 u z).symm⟩
  have iu : HasInfiniteOuterImage₂ P M D := fun U => by
    by_contra! ab
    have := compactSpace_Ge L
    have := hs_gal M
    obtain ⟨W, w, e⟩ := isOpen_induced_iff.1 (hs_map R R1 (by
      rw [MonoidHom.range_eq_top.2 fun a => ?_]
      · exact isOpen_univ
      obtain ⟨τ, t1, t2⟩ := exists_ringEquiv_lift_genericPuncture d h a.1
      obtain ⟨u, e⟩ := exists_algEquiv_eq_of_fixes_of_pu h τ (fun c m => by rw [t1, fF a c m]) fun z m => by rw [t2, fF a z (le m)]
      exact ⟨u, Subtype.ext (AlgEquiv.ext fun z => (algebraMap Ω Ω').injective (by rw [← R2, e, t1]))⟩) U.toSubgroup U.isOpen)
    obtain ⟨B, hB⟩ := hs_fin (w.mem_nhds (e.ge (one_mem (U.toSubgroup.map R))))
    have k : ∀ u : ProPGrothendieck.Ge L, (∀ x ∈ B, u.1 x = x) → u ∈ NuS L C {p} := fun u o => by
      obtain ⟨a, m, rfl⟩ := e.le (hB u.1 o)
      obtain ⟨t, t1, t2⟩ := ab a m
      exact mono ((v2 _).1 ⟨(t * a).toRingEquiv, fun z => (congrArg t (R2 a z)).trans ((fixes_constants_and_image_of_pu h ⟨t, t1⟩).1 _), jM _,
        ((sm p P F Ω' M D p2 pP gF fM h.2.2.2.1 h.2.2.2.2.2.1 naM M le_rfl D fM (fun _ o => o) h.2.2.2.2.2.1).2.2 _ fun u o _ => t2 u o).1⟩)
    obtain ⟨x, y, n⟩ := id na
    exact n (mem_proP_kernel_of_commutator_mem ubp p2 (gs p K K g).1 f d c na B.finite_toSet _ fun u o => mul_mem ((nuS_normal₂ _).conj_mem' _ (k u o) _) (inv_mem (k u o)))
  obtain ⟨τ, t1, t2⟩ := exists_ringEquiv_lift_genericPuncture d h s
  have t3 : ∀ z ∈ L, τ (J z) = J z := fun z m => (t2 z).trans (congrArg J (s.commutes ⟨z, m⟩))
  obtain ⟨θ, a1, a2⟩ := xz p P F Ω' M D p2 pP gF fM h.2.2.2.1 h.2.2.2.2.2.1 naM ne iu τ (fun u => by
    obtain ⟨ρ, b1, b2⟩ := exists_transport_along_lift h h s τ t1 t3
    obtain ⟨σ, c1, c2⟩ := exists_transport_along_lift h h s.symm τ.symm (fun c => τ.symm_apply_eq.2 (by rw [t1, s.apply_symm_apply])) fun z m => τ.symm_apply_eq.2 (t3 z m).symm
    have e : ∀ x, (σ u).1 (τ x) = τ (u.1 x) := fun x => τ.symm_apply_eq.1 (by rw [c1, τ.symm_apply_apply])
    refine ⟨σ u, ρ u, fun x => ⟨e x, (b1 u x).symm⟩, fun m => ?_, c2 P u⟩
    have := b2 P _ m
    rwa [show ρ (σ u) = u from Subtype.ext (AlgEquiv.ext fun x => τ.injective ((b1 _ x).trans (e x)))] at this) fun u => by
    obtain ⟨v, _, b, n, -⟩ := sa (R u)
    obtain ⟨η, e1, e2, e3⟩ := (v2 _).2 n
    obtain ⟨t, ht⟩ := exists_geometric_eq_of_genericPuncture h (η * (τ * u.toRingEquiv * τ⁻¹ * u.toRingEquiv⁻¹)⁻¹) (fun c => by
      obtain ⟨z, rfl⟩ := (s * (R u).1).surjective c
      change η (u (τ (u.symm (τ.symm (algebraMap Ω Ω' (s ((R u).1 z))))))) = algebraMap Ω Ω' (s ((R u).1 z))
      conv_lhs => rw [← t1, τ.symm_apply_apply, ← R2, u.symm_apply_apply, t1, R2, e1]
      exact congrArg _ ((congrArg v.1 ((R u).1.symm_apply_apply _)).trans (b z).1)) fun z m => by
      change η (u (τ (u.symm (τ.symm (J z))))) = J z
      rw [τ.symm_apply_eq.2 (t3 z m).symm, jM _ z m, t3 z m, jM _ z m, e2 z m]
    refine ⟨t.1, t.2, ?_⟩
    rwa [show t.1.toRingEquiv = _ from RingEquiv.ext ht, inv_mul_cancel_right]
  have a3 : ∀ c, θ (algebraMap Ω Ω' c) = algebraMap Ω Ω' c := fun c => a1 _ ((isAlgebraic_iff_mem_range_algebraMap le _).2 ⟨c, rfl⟩)
  obtain ⟨i⟩ := (gs p F F gF).1
  refine ⟨_, fun z => (congrArg θ (t1 z)).trans (a3 _), fun z m => (congrArg θ (t3 z m)).trans (fixes_curve_of_trivial_on_filled_group bc ubp p2 (i.comp (IsAlgClosed.lift : Ω →ₐ[F] AlgebraicClosure F).toRingHom)
    f d c na h (.ofRingEquiv (f := θ.toRingEquiv) a3) (fun u => ?_) z m), a2⟩
  obtain ⟨_, w, b1, -, b2⟩ := a2 u
  obtain ⟨v, _, c1, c2, -⟩ := sa (r w)
  refine ⟨r u, v, r1 u, fun z => ?_, mono ?_⟩
  · obtain ⟨y, rfl⟩ := s.surjective z
    change u.1 (θ (J (s y))) = θ (J (v.1 (s y)))
    rw [show v.1 (s y) = s ((r w).1 y) from (c1 y).1, ← t2, ← t2, ← r1]
    exact (b1 _).2
  · simpa using mul_mem c2 (r2 ⟨_, b2, rfl⟩)
end ProPGrothendieck.HyperbolicCurves
