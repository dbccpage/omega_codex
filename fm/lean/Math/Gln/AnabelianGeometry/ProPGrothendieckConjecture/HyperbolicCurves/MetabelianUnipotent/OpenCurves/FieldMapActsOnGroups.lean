import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Linear.Action

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.PadicSimpsonCocycles
section
variable {p : ℕ} [Fact p.Prime] {K Ω K' Ω' Q : Type} [Field K] [Field Ω] [Algebra K Ω] [Field K'] [Field Ω'] [Algebra K' Ω'] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {L : IntermediateField K Ω} {L' : IntermediateField K' Ω'} {C : Set (ValuationSubring L)} {C' : Set (ValuationSubring L')} {h : ProPGrothendieck.Ge L →* Q}
theorem Ty_of_change_of_constants {k : ProPGrothendieck.Ge L' →* Q} {J : Ω →+* Ω'} {r : ProPGrothendieck.Ge L' → ProPGrothendieck.Ge L} (e : ∀ u, k u = h (r u)) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z))
    (nu : ∀ u, u ∈ MaxProPUnramifiedKernel L' ∅ p ↔ r u ∈ MaxProPUnramifiedKernel L ∅ p) (pl : ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∈ C → ∃ W, IsPlaceTrivialOnConstants K' W ∧ W.comap (algebraMap L' Ω') ∈ C' ∧ W.comap J = V)
    (hy : ∀ t ∈ L' ⊔ algebraicClosure K' Ω', (adjoin K' {t} ⊔ algebraicClosure K' Ω').relfinrank (L' ⊔ algebraicClosure K' Ω') = 2 →
      ∃ t ∈ L ⊔ algebraicClosure K Ω, (adjoin K {t} ⊔ algebraicClosure K Ω).relfinrank (L ⊔ algebraicClosure K Ω) = 2) (T : HasLargeGenusCuspType p C h) : HasLargeGenusCuspType p C' k := by
  obtain ⟨g, n, l, V, a, b, c, d⟩ := T
  choose W w1 w2 w3 using fun i => pl (V i) (c i).1 (c i).2.1
  refine ⟨g, n, l, W, a, fun i => ⟨(b i).1, fun u m => (e u).symm ▸ (b i).2 _ ((nu u).1 m)⟩, fun i => ⟨w1 i, w2 i, fun j u m o => (c i).2.2 j _ (r ⟨u, m⟩).2 ?_⟩,
    d.imp_right fun ⟨d1, d2, d3⟩ => ⟨d1, d2.imp_right fun o => Subgroup.ext fun u => ?_, fun t m o => let ⟨s, s1, s2⟩ := hy t m o; d3 s s1 s2⟩⟩
  · rw [← w3, ← w3, ← o]
    exact SetLike.ext fun z => iff_of_eq (congrArg (· ∈ W i) (hr ⟨u, m⟩ z))
  · rw [nu, ← o, MonoidHom.mem_ker, MonoidHom.mem_ker, e]
omit [IsTopologicalGroup Q] in
theorem exists_curve_over_closed_constants₂ [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] (G : GaloisHomCondition p C h) :
    ∃ (D : _) (ψ : ProPGrothendieck.Ge (GeometricFunctionField L) ≃* ProPGrothendieck.Ge L), GaloisHomCondition p D (h.comp ψ.toMonoidHom) ∧ (∀ u x, (ψ u).1 x = u.1 x) ∧
      (∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap (GeometricFunctionField L) Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C)) ∧ ∀ u, u ∈ MaxProPUnramifiedKernel (GeometricFunctionField L) ∅ p ↔ ψ u ∈ MaxProPUnramifiedKernel L ∅ p := by
  obtain ⟨_, _, ⟨⟨a1, a2, a3, a4, -⟩, -⟩, -⟩ := galoisHomCondition_constant_extension G
  obtain ⟨-, -, -, -, ψ, S, c, c', e, hS, -⟩ := geometricGroup_comparison p K Ω L C G.1
  let χ : ProPGrothendieck.Ge (GeometricFunctionField L) ≃* (Ω ≃ₐ[GeometricFunctionField L] Ω) :=
    { toFun := fun u => u.1
      invFun := fun γ => ⟨γ, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed _ γ⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  have c1 : Continuous (χ.trans ψ) := c.comp continuous_subtype_val
  have c2 : Continuous (χ.trans ψ).symm := c'.subtype_mk _
  have e1 : ∀ u x, ((χ.trans ψ) u).1 x = u.1 x := fun u x => e _ x
  have q : ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap (GeometricFunctionField L) Ω) ∈ Subtype.val '' (S : Set (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (algebraicClosure K Ω) (GeometricFunctionField L))) ↔ V.comap (algebraMap L Ω) ∈ C) := fun V v =>
    (Subtype.val_injective.mem_set_image (a := (⟨V.comap (algebraMap (GeometricFunctionField L) Ω), fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => v.1
      (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField L) V fun a => (show a ∈ V.comap (algebraMap (GeometricFunctionField L) Ω) from e ▸ trivial))⟩ : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (algebraicClosure K Ω) (GeometricFunctionField L)))).trans (hS _)
  refine ⟨_, χ.trans ψ, ⟨⟨a1, a2, a3, a4, S.finite_toSet.image _⟩, G.2.1.comp c1, G.2.2.1.comp (χ.trans ψ).surjective, Subgroup.ext fun u => ?_⟩, e1, q,
    mem_nu_iff_map_mem_nu _ c1 c2 e1 fun _ _ => Iff.rfl⟩
  exact (SetLike.ext_iff.1 G.2.2.2 _).trans (mem_nu_iff_map_mem_nu _ c1 c2 e1 q u).symm
theorem exists_finrank_eq_two_of_relfinrank_eq_two [IsAlgClosed K] {t : Ω} (m : t ∈ L ⊔ algebraicClosure K Ω) (o : (adjoin K {t} ⊔ algebraicClosure K Ω).relfinrank (L ⊔ algebraicClosure K Ω) = 2) :
    ∃ x : L, Module.finrank K⟮x⟯ L = 2 := by
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K Ω), sup_bot_eq] at m o
  rw [sup_bot_eq] at o
  refine ⟨⟨t, m⟩, ?_⟩
  rw [← relfinrank_top_right, ← relfinrank_map_map _ _ L.val, adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  exact o
end
section
variable {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  {M : IntermediateField K Ω} {C : Set (ValuationSubring M)} {h : ProPGrothendieck.Ge M →* Q}
  {X : ClosedCurveField p} {ι : K →+* Qb p} {J : Ω →+* X.Ω} (hJ : ∀ c, J (algebraMap K Ω c) = algebraMap _ _ (ι c)) (d : Algebra.trdeg K Ω = 1) {x : Ω} (hx : Transcendental (Qb p) (J x))
include hJ d hx
omit [IsAlgClosed Ω] in
theorem exists_place_comap_eq₂ {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) : ∃ W, IsPlaceTrivialOnConstants (Qb p) W ∧ W.comap J = V := by
  have xa := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d x fun o => hx (o.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm))
  obtain ⟨j, cx, ej⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι J hJ _ rfl x xa hx
  obtain ⟨O, o, -⟩ := constantExtension_existsUnique_place K (Qb p) ι _ _ j cx (rational_residue_of_isAlgebraic K _ _ xa) ⟨V, fun c => v.2 _ (isAlgebraic_algebraMap c), v.1⟩
  obtain ⟨W, w⟩ := rep_ext (adjoin (Qb p) (Set.range J)).val.toRingHom O.1
  have e : W.comap J = V := SetLike.ext fun z => (iff_of_eq (congrArg (· ∈ W) (ej z).symm)).trans ((w (j z)).trans (SetLike.ext_iff.1 o z))
  refine ⟨W, ⟨fun t => v.1 (by rw [← e, t]; rfl), fun z m => ?_⟩, e⟩
  obtain ⟨c, rfl⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ m
  exact (w _).2 (O.2.1 c)
theorem exists_curve_group_places_base_change (hp : p ≠ 2) (G : GaloisHomCondition p C h) : ∃ (C' : _) (r : ProPGrothendieck.Ge (adjoin (Qb p) (J '' M)) →* ProPGrothendieck.Ge M), GaloisHomCondition p C' (h.comp r) ∧ Function.Surjective r ∧
    (∀ u z, J ((r u).1 z) = u.1 (J z)) ∧ (∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap M Ω) ∈ C → ∃ W, IsPlaceTrivialOnConstants (Qb p) W ∧ W.comap (algebraMap _ X.Ω) ∈ C' ∧ W.comap J = V) ∧
    ∀ u, u ∈ MaxProPUnramifiedKernel _ ∅ p ↔ r u ∈ MaxProPUnramifiedKernel M ∅ p := by
  classical
  have := G.1.2.2.2.1
  obtain ⟨_, r, ⟨⟨fg, t1, t3, t2, -⟩, -⟩, rs, hr, -⟩ := exists_baseChange_curve_surjective_hom hJ d hx groupInvariantUnderConstantChange_holds hp G
  generalize e : adjoin (Qb p) (J '' M) = M' at *
  let j : M →+* M' := (J.comp (algebraMap M Ω)).codRestrict M' fun z => e ▸ subset_adjoin _ _ ⟨z, z.2, rfl⟩
  have up : ∀ (R : Type) [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] D (l : ProPGrothendieck.Ge M →* R) D', GaloisHomCondition p D l → D'.Finite →
      (∀ V, IsPlaceTrivialOnConstants (Qb p) V → (V.comap (algebraMap M' _) ∈ D' ↔ V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ D)) → GaloisHomCondition p D' (l.comp r) := fun R _ _ _ _ D l D' a f b => by
    obtain ⟨l', a1, a2⟩ := groupInvariantUnderConstantChange_holds p K Ω R M D l hp ⟨ι⟩ a (Qb p) X.Ω ι J M' D' ⟨.id _⟩ hJ e.symm ⟨fg, t1, t3, t2, f⟩ b
    rwa [show l.comp r = l' from MonoidHom.ext fun u => (a2 u).elim fun v o =>
      (congrArg l (Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr u z).trans (o.1 z))))).trans o.2]
  let C' := ⋃ A ∈ C, {W : ValuationSubring M' | (∀ a, algebraMap (Qb p) M' a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A}
  have hC : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → (V.comap (algebraMap M' _) ∈ C' ↔ V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ C) := fun V v => by
    refine ⟨fun m => ?_, fun ⟨a, b⟩ => Set.mem_biUnion b ⟨fun a => v.2 _ (isAlgebraic_algebraMap a), rfl, not_forall.1 fun o => a (valuationSubring_eq_top_of_isAlgebraic (V.comap J) o)⟩⟩
    obtain ⟨A, a, -, rfl, z, n⟩ := Set.mem_iUnion₂.1 m
    exact ⟨fun t => n (t.ge (ValuationSubring.mem_top z.1) :), a⟩
  have G' := up Q C h C' G (G.1.2.2.2.2.biUnion fun A _ => by
    rcases Set.eq_empty_or_nonempty {W : ValuationSubring M' | (∀ a, algebraMap (Qb p) M' a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A} with q | ⟨W, a, rfl, z, n⟩
    · rw [q]; exact Set.finite_empty
    refine (NodalFibres.finite_poles_of_nonconstant X.dim fg (j z) fun o => n ?_).subset fun W' ⟨a', b, _⟩ => ⟨a', fun o => n (b ▸ o)⟩
    obtain ⟨c, hc⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ o
    show j z ∈ W
    exact (Subtype.ext hc : algebraMap (Qb p) M' c = j z) ▸ a c) hC
  refine ⟨C', r, G', rs, hr, fun V v m => ?_, fun u => ?_⟩
  · obtain ⟨W, w, rfl⟩ := exists_place_comap_eq₂ hJ d hx v
    exact ⟨W, w, (hC W w).2 ⟨v.1, m⟩, rfl⟩
  have : (MaxProPUnramifiedKernel M ∅ p).Normal := ⟨fun n a g => Subgroup.mem_sInf.2 fun U u => u.1.conj_mem _ (Subgroup.mem_sInf.1 a U u) g⟩
  have : IsClosed (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)) := by
    rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]
    exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.2.1
  have G0 := up _ ∅ (QuotientGroup.mk' (MaxProPUnramifiedKernel M ∅ p)) ∅ ⟨cv_empty_of_cv G.1, QuotientGroup.continuous_mk, QuotientGroup.mk_surjective, QuotientGroup.ker_mk' _⟩ Set.finite_empty fun V _ => by simp
  rw [← G0.2.2.2, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  rfl
end
theorem exists_group_map_of_fieldMap_agree_on_homs (ty5 : CurveTypeReduction) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    {M M' : IntermediateField (Qb p) X.Ω} {C C'} {h : ProPGrothendieck.Ge M →* P} {h' : ProPGrothendieck.Ge M' →* Q} (hp : p ≠ 2) (G : IsProPCurveGroup p C h) (G' : IsProPCurveGroup p C' h') (T : HasLargeGenusCuspType p C' h') {F : P → MetabelianPolynomialFunctions (Qb p) Q → Qb p}
    (F1 : ∀ l, Ad' l → F 1 l = 0) {θ : X.Ω ≃ₐ[Qb p] X.Ω} (n : UdG (fun x y => ∀ l, Ad' l → F x l = l.1 y) h h' θ) : ∃ ψ : P →* Q,
      (∀ (u : ProPGrothendieck.Ge M) (v : ProPGrothendieck.Ge M'), (∀ x, u.1 (θ x) = θ (v.1 x)) → ψ (h u) = h' v) ∧ ∀ l, Ad' l → ∀ x, F x l = l.1 (ψ x) := by
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  obtain ⟨_, _, t, B, π, mp, i⟩ := existsUnramifiedContinuousMap_holds p X hp M' C' Q h' G'
  let A : Cu X Q := ⟨t, B, _, π, mp⟩
  have z5 := (ty5 p X hp Q A M' C' h' G' rfl i T).1.2.1.2.2.2.2
  obtain ⟨-, ⟨D, hD⟩, -⟩ := curveProP_openSubgroups_holds p Q _ _ M' C' h' G'.1 ⟨G'.2.1, G'.2.2.1, G'.2.2.2.ge, G'.2.2.2 ▸ normal_map_Nu M' C' p⟩
  have dn : Dense (Subgroup.closure (D : Set Q) : Set Q) := fun x => hD.ge (Subgroup.mem_top x)
  obtain ⟨r, h1, h3⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := M) (M' := M') (θ.restrictScalars ℚ_[p]) n.1
  replace h3 : ∀ u x, u.1 (θ x) = θ ((r u).1 x) := h3
  have le : h.ker ≤ (h'.comp r).ker := fun u hu => by
    refine G'.2.2.2.ge (Subgroup.mem_sInf.2 fun U o => ?_)
    obtain ⟨a, b, ⟨e, c⟩, -⟩ := id o
    refine Subgroup.mem_sInf.1 (G.2.2.2.le hu) (U.comap r) ⟨a.comap r, b.preimage h1, exists_eq_pow_of_dvd_prime_pow (e := e) Fact.out ?_, fun V v m s hs => ?_⟩
    · rw [Subgroup.index_comap, ← c]
      exact Subgroup.relIndex_dvd_index_of_normal U _
    have s1 : h s = 1 := G.2.2.2.ge (Subgroup.mem_sInf.2 fun N o => o.2.2.2 V v m s hs)
    obtain ⟨y1, y2⟩ := mem_J_and_proj_eq (A := A) rfl i (r s)
    refine Subgroup.mem_sInf.1 (G'.2.2.2.le (y2.symm.trans (z5 (V.comap (θ : X.Ω →+* X.Ω)) (Pl_Qb_iff_Pl_padic.1 ⟨fun o => v.1 (eq_top_iff.2 fun z _ => ?_), fun x a => v.2 _ (a.algHom θ.toAlgHom)⟩) _ y1
      (smul_valuationSubring_eq_iff₂.2 fun z => ?_) fun l z => (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun τ => ?_))) U o
    · obtain ⟨y, rfl⟩ := θ.surjective z
      exact (o ▸ ValuationSubring.mem_top y : y ∈ V.comap (θ : X.Ω →+* X.Ω))
    · exact (iff_of_eq (congrArg (· ∈ V) (h3 s z).symm)).trans ((inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) s.1).1 hs (θ z)).symm
    obtain ⟨f, f1, -⟩ := exists_linearMap_comp_constantExtensionPoint (hom_mem_constantExtensionSpan D.finite_toSet dn z) τ
    have ad : Ad' f := fun x y => by simp [f1, (z.2.2.2 x trivial y trivial).2]
    have := n.2 s _ (h3 s) f ad
    rw [s1, F1 f ad, f1] at this
    rw [y2]
    exact this.symm
  have e := h.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv G.2.2.1) ⟨_, le⟩
  exact ⟨_, fun u v a => (e u).trans (congrArg h' (Subtype.ext (AlgEquiv.ext fun x => θ.injective ((h3 u x).symm.trans (a x))))),
    fun l a => G.2.2.1.forall.2 fun u => (n.2 u _ (h3 u) l a).trans (congrArg l.1 (e u).symm)⟩
theorem invariantMapGeometricOverBase_of_mapDetermined (ty5 : ProPGrothendieck.HyperbolicCurves.CurveTypeReduction) (_uq5 : ProPGrothendieck.HyperbolicCurves.MapDeterminedByHomAction) (ux : ProPGrothendieck.HyperbolicCurves.AnySourceSurjectionGeometric) : ProPGrothendieck.HyperbolicCurves.InvariantMapGeometricOverBase := by
  classical
  intro p _ K Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ L L' C C' h h' φ hp sp cv cv' c1 c2 c3 d1 d2 d3 ty mu ct inj inv
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have G : GaloisHomCondition p C h := ⟨cv, c1, c2, c3⟩
  have G' : GaloisHomCondition p C' h' := ⟨cv', d1, d2, d3⟩
  obtain ⟨i⟩ := (inH.emb p (algebraicClosure K Ω) K sp).1
  obtain ⟨D, ψ, A, e⟩ := galoisHomCondition_constant_extension G
  obtain ⟨D', ψ', A', e', p1, n1⟩ := exists_curve_over_closed_constants₂ G'
  refine descent_from_closed_constants (E := fun x y => ∀ l, Ad' l → φ x l = l.1 y) (cv_empty_of_cv cv) (cv_empty_of_cv cv') e e' ?_ fun a b ab u v u' v' o o' H l hl => ?_
  swap
  · obtain ⟨κ, -, k⟩ := exists_continuous_mulAut_of_conj G a
    obtain ⟨κ', c, k'⟩ := exists_continuous_mulAut_of_conj G' b
    obtain ⟨γ, hγ⟩ := inv a b κ κ' ab k k'
    obtain ⟨w, d, w1, w2, w3⟩ := hγ (h u)
    have := (additive_apply_isUnipotentPointProduct w2 hl).symm.trans (additive_apply_isUnipotentPointProduct w3 hl)
    rw [add_comm, add_right_inj, w1 l ⟨_, comp_hom_mem_Po (κ := κ'.toMonoidHom) c l⟩ rfl, H _ fun x y => (congrArg l.1 (map_mul κ' x y)).trans (hl _ _)] at this
    rw [k u v o, k' u' v' o', this]
    rfl
  have := A.1.2.2.2.1
  have := A'.1.2.2.2.1
  have d : Algebra.trdeg (algebraicClosure K Ω) Ω = 1 := (trdeg_eq_trdeg_intermediateField (GeometricFunctionField L')).trans A'.1.2.1
  have tr : Algebra.Transcendental (algebraicClosure K Ω) (GeometricFunctionField L') := trdeg_ne_zero_iff.1 (by rw [A'.1.2.1]; exact one_ne_zero)
  obtain ⟨x, hx⟩ := tr.transcendental
  obtain ⟨-, Z, z1, z2, z3⟩ := exists_countable_set_determining_hom G
  obtain ⟨-, Y, y1, y2, y3⟩ := exists_countable_set_determining_hom G'
  obtain ⟨T, hT⟩ := cv.1
  obtain ⟨T', hT'⟩ := cv'.1
  obtain ⟨X, ι, J, hJ, tx, R, fR, hR⟩ := exists_embedding_near_one_descends sp i d (x := x.1) (fun a => hx (isAlgebraic_iff.2 a)) ((z1.union y1).union (T ∪ T').countable_toSet)
  obtain ⟨E, r, B, rs, hr, -⟩ := exists_baseChange_curve_surjective_hom hJ d tx groupInvariantUnderConstantChange_holds hp A
  obtain ⟨E', r', B', rs', hr', p2, n2⟩ := exists_curve_group_places_base_change hJ d tx hp A'
  refine map_descends_along_constants hJ d tx x.2 rs hr hr' ?_
  have ty' : HasLargeGenusCuspType p E' ((h'.comp ψ'.toMonoidHom).comp r') := Ty_of_change_of_constants (J := J) (r := ψ' ∘ r') (fun _ => rfl) (fun u z => (congrArg J (e' _ z)).trans (hr' u z)) (fun u => (n2 u).trans (n1 _))
    (fun V v m => p2 V (pl_algebraicClosure_iff.2 v) ((p1 V v).2 m)) (fun t m o => by
      obtain ⟨s, o⟩ := exists_finrank_eq_two_of_relfinrank_eq_two m o
      obtain ⟨j, c, -⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι (J.comp (algebraMap (GeometricFunctionField L') Ω)) hJ (adjoin (Qb p) (J '' GeometricFunctionField L')) (by rw [Set.image_eq_range]; rfl) x (AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one A'.1.2.1 x hx) tx
      obtain ⟨y, hy⟩ := exists_finrank_eq_two_of_constant_extension c (fg_top_iff.2 (essFiniteType_iff.2 A'.1.1)) o
      exact ⟨y, sup_algebraicClosure_eq_restrictScalars.ge y.2, (relfinrank_adjoin_sup_eq_finrank y).trans hy⟩) ty
  obtain ⟨f, ⟨θ, χ, f1, f2, f3⟩, un⟩ := ux p X.Ω P Q _ _ _ _ _ _ φ _ hp B B' ty' mu ct inj (fun _ => Iff.rfl) ⟨fR.toFinset ∪ (T ∪ T').image J, fun s' κ κ' m a b => by
    obtain ⟨s, hs⟩ := hR s' (mem_Fx_iff_forall_apply_eq.2 fun z o => m z (Finset.mem_union_left _ (fR.mem_toFinset.2 o)))
    have f : ∀ z ∈ adjoin K ((T ∪ T' : Finset Ω) : Set Ω), s z = z := ringHom_eq_on_adjoin (f := (s : Ω →+* Ω)) (g := .id Ω) s.commutes fun z y =>
      J.injective ((hs z (.inr y)).trans (m _ (Finset.mem_union_right _ (Finset.mem_image_of_mem J y))))
    exact inv (.ofRingEquiv (f := s.toRingEquiv) fun z => f z ((hT.ge.trans (adjoin.mono _ _ _ (by simp))) z.2))
      (.ofRingEquiv (f := s.toRingEquiv) fun z => f z ((hT'.ge.trans (adjoin.mono _ _ _ (by simp))) z.2)) κ κ' (fun _ _ => rfl)
      (map_conj_eq_action_apply G J.injective (ψ.surjective.comp rs) (c := fun u => u.1) (fun u z => (congrArg J (e _ z)).trans (hr u z)) z2 z3 (fun z y => hs z (.inl (.inl y))) a)
      (map_conj_eq_action_apply G' J.injective (ψ'.surjective.comp rs') (c := fun u => u.1) (fun u z => (congrArg J (e' _ z)).trans (hr' u z)) y2 y3 (fun z y => hs z (.inl (.inr y))) b)⟩
  refine ⟨θ, ⟨fun z m => (f1 ⟨z, m⟩).symm ▸ (f _).2, fun u v o l hl => (f3 l hl _).trans (congrArg l.1 (f2 u v o))⟩, fun η n z m => ?_⟩
  obtain ⟨ω, o1, o2⟩ := exists_group_map_of_fieldMap_agree_on_homs ty5 (F := fun x l => φ x l) hp B B' ty' (fun l a => by simpa using additive_apply_isUnipotentPointProduct (mu 1 1) a) n
  have := un ((η.toAlgHom.comp (IntermediateField.val _)).codRestrict (IntermediateField.toSubalgebra _) fun y => n.1 y.1 y.2) ⟨η, ω, fun _ => rfl, o1, o2⟩
  rw [f1 ⟨z, m⟩, ← this]
  rfl
end ProPGrothendieck.HyperbolicCurves
