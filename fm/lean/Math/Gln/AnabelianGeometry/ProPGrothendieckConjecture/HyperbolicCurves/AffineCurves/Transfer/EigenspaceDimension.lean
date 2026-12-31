import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Transfer.SimplePolesAtCusps
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem nonneg_iff_quotient_nonneg_of_div_rem {q x ε a : ℤ} (l : 0 ≤ ε) (u : ε < q) (e : a = ε + q * x) : (0 ≤ a ↔ 0 ≤ x) ∧ (ε = 0 → (0 < a ↔ 1 ≤ x)) := by
  subst e
  refine ⟨⟨fun h => by by_contra! n; nlinarith, fun h => by nlinarith⟩, ?_⟩
  rintro rfl
  exact ⟨fun h => by by_contra! n; nlinarith, fun h => by nlinarith⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eigenspace_forms_dimension (hp : p ≠ 2) (O : OpenSubgroup Q) {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (mc : A.IsCuspMarking O.toSubgroup a b y) {η : Q → Qb p} (η1 : η 1 = 1) {M : ℕ}
    (ηM : ∀ u ∈ O, η u ^ p ^ M = 1) {ε : Fin (n + 1) → ℕ} (hε : ∀ k, ε k < p ^ M ∧ η (y k) * X.ζ M ^ ε k = 1) {Y : X.Ω} (Y0 : Y ≠ 0)
    (hY : ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, X.c (η (A.π s)) * s Y = Y) : ∃ (d : ℕ) (G : Fin d → X.Ω), LinearIndependent (Qb p) G ∧
      (∀ f, (∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, X.c (η (A.π s)) * s f = f) ∧ cwR A f ↔ f ∈ Submodule.span (Qb p) (Set.range G)) ∧ p ^ M * d + ∑ k, ε k = p ^ M * (g + n) := by
  obtain ⟨-, ⟨L, hL, gn⟩, V, s, h1, h2⟩ := mc
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp O.toSubgroup := hL ▸ fx_LO_eq_co_sub hp O
  have jo : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O.toSubgroup := fun s => by rw [fx]; rfl
  have mL : ∀ f, f ∈ L ↔ ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, s f = f := fun f => Set.ext_iff.1 hL f
  rw [← hL] at h1
  obtain ⟨-, ψ, -, -, pl⟩ := SurfaceActionWeightCriterion.curveGroupComparison_holds p X hp L g gn
  obtain ⟨_, _, _, rfl⟩ := gn
  let τ : L := ⟨A.t, (mL _).2 fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)⟩
  have rc : IsUnramifiedContinuousRep X τ.1 A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := fx ▸ co_rc0 A.mp O
  have q0 := prime_pow_ne_zero₂ (p := p) M
  let h : L := ⟨Y ^ p ^ M, (mL _).2 fun s hs => by
    conv_rhs => rw [← hY s hs, mul_pow, ← map_pow, ηM _ hs.2, map_one, one_mul, ← map_pow]⟩
  have eh : Y ^ p ^ M = h := rfl
  choose β hβ using fun k => (pl (V k)).1.1 (h1 k).1.1
  have cs : ∀ W (P : Place (Qb p) L), W.comap (algebraMap L _) = P.1 → (A.IsCuspPlace W ↔ P ∈ Set.range β) := fun W P hW => ⟨fun c => by
    obtain ⟨k, ⟨γ, m, e⟩, -⟩ := h2 W c
    exact ⟨k, Subtype.ext (((((pl (V k)).2 _ (hβ k)).2.2.2.1 W).2 ⟨γ, (jo _).2 m, e⟩).symm.trans hW)⟩, by
    rintro ⟨k, rfl⟩
    obtain ⟨γ, m, rfl⟩ := (((pl (V k)).2 _ (hβ k)).2.2.2.1 W).1 hW
    exact cusp_smul₂ ((jo _).1 m).1 (h1 k).1⟩
  have inj : Function.Injective β := fun i j e => by
    obtain ⟨γ, m, k⟩ := (((pl (V i)).2 _ (hβ i)).2.2.2.1 (V j)).1 (e ▸ hβ j)
    exact (h2 _ (h1 j).1).unique ⟨γ, (jo _).1 m, k⟩ ⟨1, (jo _).1 (one_mem _), one_smul _ _⟩
  have un : ∀ W (P : Place (Qb p) L), W.comap (algebraMap L _) = P.1 → ∃ u : L, IsUnif P u ∧ IsUniformiserIn X L W u := fun W P hW =>
    ((pl W).2 P hW).1.imp fun u hu => ⟨hu, (((pl W).2 P hW).2.1 u).2 hu⟩
  obtain ⟨D, d1, d2, d3⟩ := riemannRoch_count_of_root β inj h (q := (p ^ M : ℕ)) (by omega) (fun k => ε k) (fun k => by exact_mod_cast (hε k).1) (fun k => by
    obtain ⟨u, u1, u2⟩ := un _ _ (hβ k)
    exact pow_dvd_sub_ord_of_canonical_generator (hβ k) hp (h1 k).1.1 u1 u2 (h1 k).2.1 eh Y0 (hY _ ((jo _).1 (h1 k).2.1.1)) (by rw [(h1 k).2.2, zpow_natCast, (hε k).2])) fun P nP => by
    obtain ⟨W, hW⟩ := exists_valuationSubring_extension (algebraMap L X.Ω) P.1
    have v : IsPlaceTrivialOnConstants ℚ_[p] W := (pl W).1.2 ⟨P, hW⟩
    obtain ⟨u, u1, u2⟩ := un _ _ hW
    obtain ⟨γ, c⟩ := (lp_cg padicSimpson_w0 p X hp L τ τ.2 rc.1 (gm_mem_of_rc rc) W v).2.1
    have m := (jo _).1 c.1
    have : A.π γ = 1 := not_not.1 fun e => nP ((cs W P hW).1 ⟨v, γ, m.1, c.2.1, e⟩)
    simpa using pow_dvd_sub_ord_of_canonical_generator hW hp v u1 u2 c eh Y0 (hY _ m) (ε := 0) (by rw [this, η1]; simp)
  have ht : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => rc.1 (by rw [e]; exact isAlgebraic_algebraMap a)
  have qp : (0 : ℤ) < (p ^ M : ℕ) := by omega
  have key : ∀ f : L, f ≠ 0 → ∀ W (P : Place (Qb p) L), W.comap (algebraMap L _) = P.1 → (W ∈ X.PP A.t A.Bᶜ → (Y * f ∈ W ↔ D P ≤ formOrder₂ P (f * dx (Qb p) L τ))) ∧
      ∀ w w', IsParameterWithDlog A.t A.B W w w' → (w' * (Y * f) ∈ W ∧ (A.IsCuspPlace W ∨ W.valuation (w' * (Y * f)) < 1) ↔ D P ≤ formOrder₂ P (f * dx (Qb p) L τ)) := fun f f0 W P hW => by
    rw [ordw_mul_eq_ord_add_ordw P f0 ht]
    refine ⟨fun m => ?_, fun w w' m => ?_⟩
    · obtain ⟨u, u1, u2⟩ := un _ _ hW
      have := d2 P fun c => by
        obtain ⟨-, γ, a, b, c⟩ := (cs W P hW).2 c
        exact c (A.mp.ur W m γ a b)
      rw [coordinate_is_parameter_off_branch_set hW hp rc m u1 u2, (root_mul_mem_iff_ord_nonneg hW q0 eh Y0 f0).1, (nonneg_iff_quotient_nonneg_of_div_rem (x := ord P f - D P) le_rfl qp (by linear_combination this)).1]
      omega
    · obtain ⟨ω, ω0, rfl, o⟩ := exists_ordw_dx_eq_ord_sub_one hW (τ := τ) rc.1 m
      obtain ⟨e1, e2⟩ := root_mul_mem_iff_ord_nonneg hW q0 eh Y0 (mul_ne_zero ω0 f0)
      rw [ord_mul P ω0 f0] at e1 e2
      rw [o, show ω.1 * (Y * f) = Y * (ω * f : L) by push_cast; ring, e1, e2, cs W P hW]
      by_cases c : P ∈ Set.range β
      · obtain ⟨k, rfl⟩ := c
        rw [(nonneg_iff_quotient_nonneg_of_div_rem (x := ord (β k) ω + ord (β k) f - D (β k) - 1) (ε := ε k) (q := (p ^ M : ℕ)) (by omega) (by exact_mod_cast (hε k).1) (by linear_combination d1 k)).1]
        simp only [Set.mem_range_self, true_or, and_true]
        omega
      · obtain ⟨i1, i2⟩ := nonneg_iff_quotient_nonneg_of_div_rem (a := ord P h + (p ^ M : ℕ) * (ord P ω + ord P f)) (x := ord P ω + ord P f - D P) le_rfl qp (by linear_combination d2 P c)
        simp only [c, false_or, i1, i2 rfl]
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
  refine ⟨_, μ ∘ bs, bs.linearIndependent.map' μ (LinearMap.ker_eq_bot'.2 fun z e => ?_), fun f => ?_, by exact_mod_cast d3⟩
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
