import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.PolynomialFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroHomomorphisms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.FieldOfCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ExactCase

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.SurfaceGroupOuterActions
section
variable {k F F' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  [Field F'] [Algebra (RatFunc k) F'] [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F']
omit [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] in
theorem notMem_bot_of_transcendental {v : F} (h : Transcendental k v) : v ∉ (⊥ : IntermediateField k F) := fun m => let ⟨c, e⟩ := mem_bot.1 m; h (e ▸ isAlgebraic_algebraMap c)
theorem mu_can (j : F →ₐ[k] F') {v : F} (h : Transcendental k v) : can k F ≤ (can k F').comap j := by
  let _ : Algebra F F' := j.toRingHom.toAlgebra
  have : IsScalarTower k F F' := .of_algebraMap_eq fun c => (j.commutes c).symm
  have h' : Transcendental k (j v) := fun a => h ((isAlgebraic_algHom_iff j j.injective).1 a)
  have := (finiteDimensional_and_genus_of_subfield_ne_bot (M := F') ⟨_, inferInstance, inferInstance, rfl⟩ v (notMem_bot_of_transcendental h')).1
  have P : ∀ f ∈ WW (0 : Dv k F), j (f / dx k F v) * dx k F' (j v) ∈ WW (0 : Dv k F') := fun f m => (conormProperties_holds₂ k F F' _ v).1 (by rwa [div_mul_cancel₀ _ (dx_ne_zero_of_transcendental h)])
  refine adjoin_le_iff.2 ?_
  rintro _ ⟨f, a, g, b, rfl⟩
  refine subset_adjoin k (rat k F') ⟨_, P f a, _, P g b, ?_⟩
  rw [mul_div_mul_right _ _ (dx_ne_zero_of_transcendental h'), ← map_div₀, div_div_div_cancel_right₀ (dx_ne_zero_of_transcendental h)]; rfl
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem mu_mv {u x : X.Ω} (hu : Transcendental (Qb p) u) (hx : Transcendental (Qb p) x) : ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, θ u = x := by
  obtain ⟨θ, e⟩ := exists_algEquiv_extending_of_isAlgebraic (Qb p)⟮x⟯.val (Qb p)⟮u⟯.val ((RatFunc.algEquivOfTranscendental u hu).symm.trans (RatFunc.algEquivOfTranscendental x hx))
    (by rw [fieldRange_val]; exact isAlgebraic_adjoin_transcendental hx) (by rw [fieldRange_val]; exact isAlgebraic_adjoin_transcendental hu)
  exact ⟨θ, by simpa using e (RatFunc.algEquivOfTranscendental u hu RatFunc.X)⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_genus_ge_six_not_hyperelliptic {x : X.Ω} (hx : Transcendental (Qb p) x) : ∃ (M : IntermediateField (Qb p) X.Ω) (g : ℕ), 6 ≤ g ∧ IsFunctionFieldOfGenus (Qb p) M g ∧ ∀ t : M, Module.finrank (Qb p)⟮t⟯ M ≠ 2 := by
  classical
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ (2 * 6 + 1) - 1) two_pos
  have ty : Transcendental (Qb p) y := fun a => hx (IsAlgebraic.of_pow (n := 2 * 6 + 1) (by omega) (by simpa [hy] using (a.pow 2).add isAlgebraic_one))
  have G := (notMem_adjoin_and_gn_of_sq_eq_pow_sub_one hx hy).2
  set F := adjoin (Qb p) (insert y {x}) with hF
  let x' : F := ⟨x, subset_adjoin _ _ (by simp)⟩
  have tx : Transcendental (Qb p) x' := fun a => hx (isAlgebraic_iff.1 a)
  have G' := G
  obtain ⟨_, _, _, e⟩ := G'
  obtain ⟨u, uc, tu⟩ : ∃ u ∈ can (Qb p) F, Transcendental (Qb p) u := by
    obtain h | ⟨h, -⟩ := (canonicalMapDegree_holds (Qb p) F (by omega)).1
    · exact ⟨x', h ▸ mem_top, tx⟩
    by_contra! n
    have : FiniteDimensional (can (Qb p) F) F := Module.finite_of_finrank_pos (by omega)
    have : Algebra.IsAlgebraic (Qb p) (can (Qb p) F) := ⟨fun z => isAlgebraic_iff.2 (not_not.1 (n z.1 z.2))⟩
    exact tx ((Algebra.IsAlgebraic.trans (Qb p) (can (Qb p) F) F).isAlgebraic _)
  have tu' : Transcendental (Qb p) u.1 := fun a => tu (isAlgebraic_iff.2 a)
  obtain ⟨θ, h1⟩ := mu_mv tu' hx
  obtain ⟨η, h2⟩ := mu_mv tu' ty
  let s : Finset X.Ω := {x, θ x, θ y, η x, η y}
  have := isAlgebraic_adjoin_transcendental hx
  obtain ⟨n, N⟩ := exists_genus_of_adjoin_finset _ hx s _ rfl (subset_adjoin _ _ (by simp [s]))
  have J : ∀ (σ : X.Ω ≃ₐ[Qb p] X.Ω) (L : IntermediateField (Qb p) X.Ω), σ x ∈ L → σ y ∈ L → ∃ j : F →ₐ[Qb p] L, ∀ z, (j z).1 = σ z := fun σ L a b =>
    ⟨(σ.toAlgHom.comp F.val).codRestrict L.toSubalgebra fun z => (adjoin_le_iff.2 (by rintro _ (rfl | rfl); exacts [b, a]) : F ≤ L.comap σ.toAlgHom) z.2, fun _ => rfl⟩
  have K : ∀ {L : Type} [Field L] [Algebra (Qb p) L] {m}, IsFunctionFieldOfGenus (Qb p) L m → (F →ₐ[Qb p] L) → 6 ≤ m := fun {L} _ _ m h j => by
    obtain ⟨r, a, b, -⟩ := (genusBasicProperties_holds _ L F m h).2 j fun o => notMem_bot_of_transcendental (fun a => tx ((isAlgebraic_algHom_iff j j.injective).1 a)) (o ▸ ⟨x', rfl⟩)
    exact genus_unique₂ G b ▸ a
  obtain ⟨j, hj⟩ := J θ (adjoin (Qb p) s) (subset_adjoin _ _ (by simp [s])) (subset_adjoin _ _ (by simp [s]))
  obtain ⟨i, hi⟩ := J η (adjoin (Qb p) s) (subset_adjoin _ _ (by simp [s])) (subset_adjoin _ _ (by simp [s]))
  have n6 := K N j
  refine ⟨_, n, n6, N, fun t ht => ?_⟩
  have N' := N
  obtain ⟨_, _, _, rfl⟩ := N'
  obtain ⟨c1, c2⟩ := canonicalMapDegree_holds (Qb p) (adjoin (Qb p) (s : Set X.Ω)) (by omega)
  obtain ⟨-, w, hw⟩ := c1.resolve_left fun o => c2.1 o ⟨t, ht⟩
  have a : j u ∈ (Qb p)⟮w⟯ := hw ▸ mu_can j tu uc
  have b : i u ∈ (Qb p)⟮w⟯ := hw ▸ mu_can i tu uc
  obtain ⟨l, -⟩ := J 1 (lift (Qb p)⟮w⟯) ⟨_, a, (hj u).trans h1⟩ ⟨_, b, (hi u).trans h2⟩
  obtain ⟨-, m, R⟩ := finiteDimensional_and_genus_of_subfield_ne_bot (M' := (Qb p)⟮w⟯) N ⟨_, a⟩ (notMem_bot_of_transcendental fun o => tu ((isAlgebraic_algHom_iff j j.injective).1 o))
  have := K R ((liftAlgEquiv _).symm.toAlgHom.comp l)
  obtain ⟨_, _, _, rfl⟩ := R
  rw [(w63_G0 _ _).2 ⟨AdjoinSimple.gen _ w, lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)⟩] at this
  omega
theorem symplectic_generators_sumElim (Y : ClosedProPSurfaceGroup p) : Y.IsSurfaceSystemOf ⊤ (Sum.elim Y.a Y.b) := by
  let e : Y.Q →* (⊤ : Subgroup Y.Q) := (MonoidHom.id _).codRestrict _ fun _ => trivial
  refine ⟨isOpen_univ, fun i => e (Sum.elim Y.a Y.b i), fun _ => rfl, Y.sf.1, (ProSigmaSurfaceGroups.map_surfaceRel e Y.a Y.b).symm.trans ((congrArg e Y.sf.2.1).trans (map_one e)), fun P _ _ o α β r => ?_⟩
  obtain ⟨t, ⟨a, b, c⟩, u⟩ := Y.sf.2.2 P o α β r
  exact ⟨t.comp (Subgroup.subtype _), ⟨a.comp_continuous continuous_subtype_val, b, c⟩, fun s ⟨a, b, c⟩ => by
    rw [← u (s.comp e) ⟨a.comp_continuous (continuous_id.subtype_mk _), b, c⟩]; rfl⟩
theorem mu_tw (Y : ClosedProPSurfaceGroup p) (i : Ix Y.g) : ∃ α : Y.Q →* Y.Q, Continuous α ∧ Function.Bijective α ∧ ∀ k, α (Sum.elim Y.a Y.b k) = Sum.elim Y.a Y.b k * if k = i then Sum.elim Y.a Y.b i.swap else 1 := by
  obtain ⟨κ, c, e⟩ := A.exists_continuous_hom_of_relation_eq_one (proP_su_group Y) Y.sf (fun k => Sum.elim Y.a Y.b k * if k = i then Sum.elim Y.a Y.b i.swap else 1) (by
    refine Eq.trans (congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))) Y.sf.2.1
    rcases i with i | i <;> by_cases h : j = i <;> simp [h, mul_assoc])
  have s : Function.Surjective κ := M.mk_dense (proP_su_group Y) Y.sf κ.range (isCompact_range c).isClosed fun k => by
    by_cases h : k = i
    · refine ⟨Sum.elim Y.a Y.b k * (Sum.elim Y.a Y.b i.swap)⁻¹, ?_⟩
      rw [map_mul, map_inv, e, e, if_pos h, if_neg (by cases i <;> simp), mul_one, mul_inv_cancel_right]
    · exact ⟨_, by rw [e, if_neg h, mul_one]⟩
  exact ⟨κ, c, ⟨A.injective_of_continuous_surjective_hopfian (proP_su_group Y) Y.sf c s, s⟩, e⟩
theorem mu_fz {M M' : IntermediateField (Qb p) X.Ω} {P Q : Type} [Group P] [TopologicalSpace P] [T2Space P] [Group Q] [TopologicalSpace Q] {h : Ge M →* P} {h' : Ge M' →* Q} (G : IsProPCurveGroup p ∅ h) (G' : IsProPCurveGroup p ∅ h')
    (θ : X.Ω ≃ₐ[Qb p] X.Ω) (ψ : P →* Q) (a : ∀ z ∈ M', θ z ∈ M) (b : ∀ (u : Ge M) (u' : Ge M'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → ψ (h u) = h' u') :
    HodgeTateWeightZeroPart p h' ⊤ ≤ (HodgeTateWeightZeroPart p h ⊤).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] fun x => ⟨ψ x.1, trivial⟩) := by
  classical
  have := G.1.2.2.2.1
  obtain ⟨Γ, c, e⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (θ.restrictScalars ℚ_[p]) a
  obtain ⟨φ, cφ, f⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G (h'.comp Γ) (G'.2.1.comp c) fun n o => (b n _ (e n)).symm.trans ((congrArg ψ (G.2.2.2.ge o)).trans (map_one ψ))
  obtain rfl : φ = ψ := MonoidHom.ext (G.2.2.1.forall.2 fun u => (f u).trans (b u _ (e u)).symm)
  refine Submodule.span_le.2 fun l ⟨c1, c2, S, H⟩ => Submodule.subset_span ⟨c1.comp ((cφ.comp continuous_subtype_val).subtype_mk _), fun x y => (congrArg l (Subtype.ext (map_mul φ _ _))).trans (c2 _ _),
    S.image θ, fun s hs σ cσ hσ u v x y o hx hy => ?_⟩
  obtain ⟨t, ht, -⟩ := exists_aut_conj_res_eq θ s
  refine H t (fun z m => θ.injective ((ht z).trans (hs _ (Finset.mem_image_of_mem _ m)))) σ cσ (fun c d k => hσ c d ?_) (Γ u) (Γ v) _ _ (fun z => θ.injective ?_)
    ((f u).symm.trans (congrArg φ hx)) ((f v).symm.trans (congrArg φ hy))
  · rw [← θ.commutes, ← ht, k, θ.commutes]
  · exact (e v _).symm.trans ((congrArg v.1 (ht z)).trans ((o _).trans ((congrArg s (e u z)).trans (ht _).symm)))
end ProPGrothendieck.HyperbolicCurves
