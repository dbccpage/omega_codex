import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Transfer.EigenspaceDimension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.FieldOfCovering

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem riemannRoch_count_of_unramified_root {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {h : F} (h0 : h ≠ 0) {q : ℕ} (q0 : q ≠ 0) (h2 : ∀ P : Place k F, (q : ℤ) ∣ ord P h) :
    ∃ D : FunctionFieldAdelesRiemannRoch.Dv k F, (∀ P, q * D P = -ord P h) ∧ ((∃ f, f ^ q = h) → Module.finrank k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D) = gen k F) ∧
      ((∀ f ≠ 0, ∀ c : k, f ^ q ≠ algebraMap k F c * h) → Module.finrank k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D) + 1 = gen k F) := by
  let D : FunctionFieldAdelesRiemannRoch.Dv k F := (-dv k h).mapRange (· / q) (by simp)
  have e : ∀ P, q * D P = -ord P h := fun P => Int.mul_ediv_cancel' (h2 P).neg_right
  have qp : (0 : ℤ) < q := by omega
  have d : deg D = 0 := by
    have : (q : ℤ) * deg D = 0 := by rw [← deg_smul, show (q : ℤ) • D = 0 - dv k h from Finsupp.ext fun P => by simpa [principal_divisor_apply_eq_ord] using e P, deg_sub, deg_principal_divisor_eq_zero₂, deg_zero, sub_zero]
    exact (mul_eq_zero.1 this).resolve_left qp.ne'
  have r := riemann_roch₂ D
  have l := dim_riemannRoch_le_deg_add_one (D := D) (by omega)
  rw [dm_WW_eq_finrank_WS] at r
  refine ⟨D, e, fun ⟨f, hf⟩ => ?_, fun n => ?_⟩
  · have := (dim_riemannRoch_pos_iff D).2 ⟨f, by rintro rfl; exact h0 (by rw [← hf, zero_pow q0]), fun P => by
      have := e P
      rw [← hf, ord_pow] at this
      nlinarith⟩
    omega
  · have : ¬ 0 < dm k (LL D) := fun o => by
      obtain ⟨f, f0, hf⟩ := (dim_riemannRoch_pos_iff D).1 o
      obtain ⟨c, hc⟩ := exists_const_of_ord_nonneg (k := k) (f := f ^ q / h) fun P => by
        rw [ord_div _ (pow_ne_zero _ f0) h0, ord_pow]
        nlinarith [hf P, e P]
      exact n f f0 c (by rw [← hc, div_mul_cancel₀ _ h0])
    omega
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
theorem exists_layer_field_genus_of_isProPSurfaceGroup [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (o : IsOpen (O : Set Q)) [O.Normal]
    {h : ℕ} {a b : Fin h → O} (sf : IsProPSurfaceGroup p a b) : ∃ L : IntermediateField (Qb p) X.Ω, L = A.LayerFunctionSet O ∧ IsFunctionFieldOfGenus (Qb p) L h := by
  obtain ⟨M, C, k, G, hJ, hI⟩ := tg
  have := G.1.2.2.2.1
  obtain ⟨-, -, hP⟩ := compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)
  obtain ⟨L, ML, cL, hL, hO, eL⟩ := mk_fld hJ hI G o
  have := cL.2.2.2.1
  have := isGalois_of_isAlgebraic_ambient (L := L)
  have : IsAlgClosure L X.Ω := ⟨inferInstance, inferInstance⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  obtain ⟨g, gn⟩ := exists_genus_of_curve cL
  obtain ⟨ρ, ρc, hρ, ρs⟩ : ∃ ρ : (X.Ω ≃ₐ[L] X.Ω) →* ProPGrothendieck.Ge M, Continuous ρ ∧ (∀ t x, (ρ t).1 x = t x) ∧ ∀ s : ProPGrothendieck.Ge M, (∀ x ∈ L, s.1 x = x) → s ∈ ρ.range := by
    obtain ⟨ρ, ρc, hρ, ρs⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup ML
    refine ⟨ρ.comp (geometricGroupEquiv₂ L).toMonoidHom, ρc.comp (continuous_geometricGroupEquiv L), fun t => hρ _, fun s h => ?_⟩
    obtain ⟨u, rfl⟩ := ρs s h
    exact ⟨u.1, rfl⟩
  have hr : ρ.range = O.comap k := le_antisymm (by
    rintro _ ⟨γ, rfl⟩
    exact (hL _).2 fun z m => (hρ γ z).trans (γ.commutes ⟨z, m⟩)) fun u m => ρs u ((hL u).1 m)
  have hm : ∀ γ, (k.comp ρ) γ ∈ O := fun γ => hr.le ⟨γ, rfl⟩
  obtain ⟨r, re⟩ : ∃ r : (X.Ω ≃ₐ[L] X.Ω) →* O, ∀ γ, (r γ).1 = k (ρ γ) := ⟨(k.comp ρ).codRestrict O hm, fun _ => rfl⟩
  have rc : Continuous r := continuous_induced_rng.2 ((G.2.1.comp ρc).congr fun γ => (re γ).symm)
  have rs : Function.Surjective r := fun v => by
    obtain ⟨u, e⟩ := G.2.2.1 v.1
    obtain ⟨γ, rfl⟩ := hr.ge (show k u ∈ O from e ▸ v.2)
    exact ⟨γ, Subtype.ext ((re γ).trans e)⟩
  have gr : CurveSurfaceGroup.Grp p (∅ : Finset (Place (Qb p) L)) r := by
    refine ⟨rc, rs, fun γ => (level_quotient_eq_one_iff_forall_open_normal hP k G.2.2.1 ρ ρc (fun a b e => AlgEquiv.ext fun z => by rw [← hρ, e, hρ]) o hr
      (placeStabilizingElements M) ?_ ?_ _ (fun v => Iff.rfl) r rc re rs (.id O) continuous_id Function.surjective_id ?_ γ).trans ?_⟩
    · rintro δ ⟨W, v, h⟩ c
      exact ⟨(algEquivMulEquivFixing X M c.1).1 • W, Pl_smul_valuationSubring v _, fun z => mem_smul_valuationSubring_iff_inv_apply_mem.trans ((h _).trans apply_mem_smul_valuationSubring_iff.symm)⟩
    · refine fun U h1 h2 h3 h4 => G.2.2.2.le.trans (sInf_le ⟨h1, h2, h3, fun W v m δ h => h4 δ ⟨W, Pl_Qb_iff_Pl_padic.1 v, (inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) _).1 h⟩ ?_⟩)
      exact G.2.2.2.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 W v m δ h)
    · refine le_antisymm (fun v (e : v = 1) => e ▸ one_mem _) (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (isClosed_singleton (x := (1 : O))))
      rintro v ⟨δ, ⟨W, w, h⟩, e⟩
      exact Subtype.ext (e.symm.trans ((not_cusp_iff_stabilizer_trivial hJ hI w).1 (nc W) δ h))
    · refine forall₄_congr fun U _ _ _ => imp_congr_left ⟨fun h b W δ n i => h δ ⟨W, (pl_iff_exists_place_comap_eq₂ W).2 ⟨b, i.1⟩, fun z => ?_⟩, fun h δ ⟨W, v, i⟩ => ?_⟩
      · rw [hρ]
        exact i.2 z
      · obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W).1 v
        exact h b W δ (by simp) ⟨e, fun z => by rw [← hρ]; exact i z⟩
  refine ⟨L, eL, ?_⟩
  rwa [(genus_eq_iff_ker_le_unramifiedKernel ⟨RingHom.id _⟩ gn (presentation_of_isProPSurfaceGroup sf) r rc rs fun γ => (gr.2.2 γ).2).2 fun γ => (gr.2.2 γ).1]
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_basis_eigenforms_dim_eq_genus_or_pred (hp : p ≠ 2) (nc : ∀ V, ¬ A.IsCuspPlace V) (O : OpenSubgroup Q) {g : ℕ} (mc : ∃ L : IntermediateField (Qb p) X.Ω, L = A.LayerFunctionSet O.toSubgroup ∧ IsFunctionFieldOfGenus (Qb p) L g) {η : Q → Qb p} (η1 : η 1 = 1) {M : ℕ}
    (ηM : ∀ u ∈ O, η u ^ p ^ M = 1) {Y : X.Ω} (Y0 : Y ≠ 0)
    (hY : ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, X.c (η (A.π s)) * s Y = Y) : ∃ (d : ℕ) (G : Fin d → X.Ω), LinearIndependent (Qb p) G ∧
      (∀ f, (∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, X.c (η (A.π s)) * s f = f) ∧ cwR A f ↔ f ∈ Submodule.span (Qb p) (Set.range G)) ∧
      ((∀ u ∈ O, η u = 1) → d = g) ∧ ((∃ s ∈ A.LayerAutomorphismSet O.toSubgroup, η (A.π s) ≠ 1) → d + 1 = g) := by
  obtain ⟨L, hL, gn⟩ := mc
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp O.toSubgroup := hL ▸ fx_LO_eq_co_sub hp O
  have jo : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O.toSubgroup := fun s => by rw [fx]; rfl
  have mL : ∀ f, f ∈ L ↔ ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, s f = f := fun f => Set.ext_iff.1 hL f
  obtain ⟨-, ψ, -, -, pl⟩ := SurfaceActionWeightCriterion.curveGroupComparison_holds p X hp L g gn
  obtain ⟨_, _, _, rfl⟩ := gn
  let τ : L := ⟨A.t, (mL _).2 fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)⟩
  have rc : IsUnramifiedContinuousRep X τ.1 A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := fx ▸ co_rc0 A.mp O
  have q0 := prime_pow_ne_zero₂ (p := p) M
  let h : L := ⟨Y ^ p ^ M, (mL _).2 fun s hs => by
    conv_rhs => rw [← hY s hs, mul_pow, ← map_pow, ηM _ hs.2, map_one, one_mul, ← map_pow]⟩
  have eh : Y ^ p ^ M = h := rfl
  have un : ∀ W (P : Place (Qb p) L), W.comap (algebraMap L _) = P.1 → ∃ u : L, IsUnif P u ∧ IsUniformiserIn X L W u := fun W P hW =>
    ((pl W).2 P hW).1.imp fun u hu => ⟨hu, (((pl W).2 P hW).2.1 u).2 hu⟩
  obtain ⟨D, d2, d3⟩ := riemannRoch_count_of_unramified_root (k := Qb p) (h := h) (fun o => pow_ne_zero _ Y0 (by rw [eh, o]; rfl)) q0 fun P => by
    obtain ⟨W, hW⟩ := exists_valuationSubring_extension (algebraMap L X.Ω) P.1
    have v : IsPlaceTrivialOnConstants ℚ_[p] W := (pl W).1.2 ⟨P, hW⟩
    obtain ⟨u, u1, u2⟩ := un _ _ hW
    obtain ⟨γ, c⟩ := (lp_cg padicSimpson_w0 p X hp L τ τ.2 rc.1 (gm_mem_of_rc rc) W v).2.1
    have m := (jo _).1 c.1
    have : A.π γ = 1 := not_not.1 fun e => nc W ⟨v, γ, m.1, c.2.1, e⟩
    simpa using pow_dvd_sub_ord_of_canonical_generator hW hp v u1 u2 c eh Y0 (hY _ m) (ε := 0) (by rw [this, η1]; simp)
  replace d3 := And.intro (fun (e : ∀ u ∈ O, η u = 1) => d3.1 ⟨⟨Y, (mL _).2 fun s hs => by simpa [e _ hs.2] using hY s hs⟩, rfl⟩)
    fun (⟨s, hs, n⟩ : ∃ s ∈ A.LayerAutomorphismSet O.toSubgroup, η (A.π s) ≠ 1) => d3.2 fun f f0 c e => n (by
      have e' : (f.1 / Y) ^ p ^ M = algebraMap (Qb p) _ c := by
        rw [div_pow, div_eq_iff (pow_ne_zero _ Y0)]; exact congrArg Subtype.val e
      obtain ⟨a, ha⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow (Nat.pos_of_ne_zero q0) (e' ▸ isAlgebraic_algebraMap c))
      have k : s (f.1 / Y) = f.1 / Y := (mL _).1 (ha ▸ L.algebraMap_mem a) s hs
      rw [map_div₀, (mL _).1 f.2 s hs, div_eq_div_iff ((map_ne_zero _).2 Y0) Y0, mul_right_inj' (by simpa using f0)] at k
      have := hY s hs
      rw [← k, mul_eq_right₀ Y0, ← map_one X.c] at this
      exact X.c.injective this)
  have ht : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => rc.1 (by rw [e]; exact isAlgebraic_algebraMap a)
  have qp : (0 : ℤ) < (p ^ M : ℕ) := by omega
  have key : ∀ f : L, f ≠ 0 → ∀ W (P : Place (Qb p) L), W.comap (algebraMap L _) = P.1 → (W ∈ X.PP A.t A.Bᶜ → (Y * f ∈ W ↔ D P ≤ formOrder₂ P (f * dx (Qb p) L τ))) ∧
      ∀ w w', IsParameterWithDlog A.t A.B W w w' → (w' * (Y * f) ∈ W ∧ (A.IsCuspPlace W ∨ W.valuation (w' * (Y * f)) < 1) ↔ D P ≤ formOrder₂ P (f * dx (Qb p) L τ)) := fun f f0 W P hW => by
    rw [ordw_mul_eq_ord_add_ordw P f0 ht]
    refine ⟨fun m => ?_, fun w w' m => ?_⟩
    · obtain ⟨u, u1, u2⟩ := un _ _ hW
      rw [coordinate_is_parameter_off_branch_set hW hp rc m u1 u2, (root_mul_mem_iff_ord_nonneg hW q0 eh Y0 f0).1, (nonneg_iff_quotient_nonneg_of_div_rem (x := ord P f - D P) le_rfl qp (by linear_combination d2 P)).1]
      omega
    · obtain ⟨ω, ω0, rfl, o⟩ := exists_ordw_dx_eq_ord_sub_one hW (τ := τ) rc.1 m
      obtain ⟨e1, e2⟩ := root_mul_mem_iff_ord_nonneg hW q0 eh Y0 (mul_ne_zero ω0 f0)
      rw [ord_mul P ω0 f0] at e1 e2
      rw [o, show ω.1 * (Y * f) = Y * (ω * f : L) by push_cast; ring, e1, e2]
      obtain ⟨i1, i2⟩ := nonneg_iff_quotient_nonneg_of_div_rem (a := ord P h + (p ^ M : ℕ) * (ord P ω + ord P f)) (x := ord P ω + ord P f - D P) le_rfl qp (by linear_combination d2 P)
      simp only [nc W, false_or, i1, i2 rfl]
      omega
  have pm : ∀ {W : X.ValuationRings} {w w'}, IsParameterWithDlog A.t A.B W w w' → IsPlaceTrivialOnConstants ℚ_[p] W := fun h => h.elim (·.1.1) (·.1)
  have k2 : ∀ f : L, cwR A (Y * f) ↔ f * dx (Qb p) L τ ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D := fun f => by
    rcases eq_or_ne f 0 with rfl | f0
    · simp [cwR]
    rw [mem_formSubspaceOfDivisor_iff, or_iff_right (mul_ne_zero f0 ht)]
    refine ⟨fun r P => ?_, fun r => ⟨fun W => ?_, fun W w w' m => ?_⟩⟩
    · obtain ⟨W, hW⟩ := exists_valuationSubring_extension (algebraMap L X.Ω) P.1
      have v : IsPlaceTrivialOnConstants ℚ_[p] W := (pl W).1.2 ⟨P, hW⟩
      by_cases m : W ∈ X.PP A.t A.Bᶜ
      · exact ((key f f0 W P hW).1 m).1 (r.1 ⟨W, m⟩)
      obtain ⟨w, w', c⟩ : ∃ w w', IsParameterWithDlog A.t A.B W w w' := by
        by_cases tW : A.t ∈ W
        · exact ⟨_, _, .inl ⟨⟨v, tW, not_not.1 fun n => m ⟨v, tW, n⟩⟩, rfl, rfl⟩⟩
        · exact ⟨_, _, .inr ⟨v, tW, rfl, rfl⟩⟩
      exact ((key f f0 W P hW).2 w w' c).1 (r.2 W w w' c)
    · obtain ⟨P, hW⟩ := (pl W).1.1 W.2.1
      exact ((key f f0 W P hW).1 W.2).2 (r P)
    · obtain ⟨P, hW⟩ := (pl W).1.1 (pm m)
      exact ((key f f0 W P hW).2 w w' m).2 (r P)
  have := finiteDimensional_WS D
  let μ : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D →ₗ[Qb p] X.Ω := LinearMap.mulLeft _ Y ∘ₗ L.val.toLinearMap ∘ₗ LinearMap.mulRight _ (dx (Qb p) L τ)⁻¹ ∘ₗ (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D).subtype
  have hμ : ∀ z, μ z = Y * (z.1 * (dx (Qb p) L τ)⁻¹ : L) := fun _ => rfl
  let bs := Module.finBasis (Qb p) (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D)
  refine ⟨_, μ ∘ bs, bs.linearIndependent.map' μ (LinearMap.ker_eq_bot'.2 fun z e => ?_), fun f => ?_, d3⟩
  · rw [hμ, mul_eq_zero, or_iff_right Y0, ZeroMemClass.coe_eq_zero, mul_eq_zero, or_iff_left (inv_ne_zero ht)] at e
    exact Subtype.ext e
  rw [Set.range_comp, ← Submodule.map_span, bs.span_eq, Submodule.map_top]
  refine ⟨fun ⟨e, r⟩ => ?_, ?_⟩
  · let z : L := ⟨f / Y, (mL _).2 fun s hs => by
      have n : X.c (η (A.π s)) ≠ 0 := fun o => Y0 (by rw [← hY s hs, o, zero_mul])
      rw [map_div₀, ← mul_div_mul_left _ _ n, e s hs, hY s hs]⟩
    have ez : Y * z = f := mul_div_cancel₀ _ Y0
    exact ⟨⟨_, (k2 z).1 (ez ▸ r)⟩, by rw [hμ, mul_inv_cancel_right₀ ht, ez]⟩
  · rintro ⟨z, rfl⟩
    rw [hμ]
    exact ⟨fun s hs => by rw [map_mul, ← mul_assoc, hY s hs, (mL _).1 (SetLike.coe_mem _) s hs], (k2 _).2 (by rw [inv_mul_cancel_right₀ ht]; exact z.2)⟩
end ProPGrothendieck.HyperbolicCurves
