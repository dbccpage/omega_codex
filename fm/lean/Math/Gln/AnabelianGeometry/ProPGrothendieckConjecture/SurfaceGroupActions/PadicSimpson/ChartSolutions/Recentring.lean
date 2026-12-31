import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.KummerCocycleChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X)
theorem eventually_norm_eq_of_ne_zero {K : Type} [NormedField K] [IsUltrametricDist K] {w : K} (h : w ≠ 0) : ∀ᶠ y in 𝓝 w, ‖y‖ = ‖w‖ := by
  simpa using (IsUltrametricDist.isOpen_sphere (0 : K) (norm_ne_zero_iff.2 h)).eventually_mem (x := w) (by simp)
theorem eventually_mem_chartDomain_diff_zero {w : Qb p} (h : w ∈ c.Z \ {0}) : ∀ᶠ y in 𝓝 w, y ∈ c.Z \ {0} := by
  have g0 : Polynomial.aeval w c.g ≠ 0 := fun e => by simpa [e] using h.1.2.2
  filter_upwards [eventually_norm_eq_of_ne_zero (w := w) h.2, (c.g.continuous_aeval.tendsto w).eventually (eventually_norm_eq_of_ne_zero g0)] with y a b
  exact ⟨⟨a ▸ h.1.1, a ▸ h.1.2.1, b ▸ h.1.2.2⟩, fun e => h.2 (norm_eq_zero.1 (by rw [← a, Set.mem_singleton_iff.1 e, norm_zero]))⟩
theorem exists_rootTower_sign_km_logDeriv {t : X.Ω} {a b : Qb p} (h : t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) : ∃ (R : ℕ → X.Ω) (σ : ℤ), (∀ m, R (m + 1) ^ p = R m) ∧ t = X.c a + X.c b * R 0 ∧
    c.τ 0 = R 0 ^ σ ∧ R 0 = c.τ 0 ^ σ ∧ σ * σ = 1 ∧ (∀ s x, X.Km c.τ s x → X.Km R s (σ * x)) ∧ ∀ D : Derivation (Qb p) X.Ω X.Ω, D (c.τ 0) / c.τ 0 = σ * D (R 0) / R 0 := by
  rcases h with h | h
  · exact ⟨c.τ, 1, c.rt, h, by simp, by simp, rfl, fun s x k => by simpa using k, by simp⟩
  refine ⟨fun m => (c.τ m)⁻¹, -1, fun m => by rw [inv_pow, c.rt], by rwa [← div_eq_mul_inv], by simp, by simp, rfl, fun s x k m => ?_, fun D => ?_⟩
  · have := rootOfUnityPadicPow_add_cyclotomicChar_mul (X := X) m x (((-1 : ℤ) : ℤ_[p]) * x) 1
    rw [map_one, show x + ((1 : ℤ_[p]ˣ) : ℤ_[p]) * (((-1 : ℤ) : ℤ_[p]) * x) = 0 by simp, rootOfUnityPadicPow_zero, AlgEquiv.one_apply] at this
    have := congrArg X.c this
    simp only [rootOfUnityPadicPow, map_one, map_mul, map_pow] at this
    simp only [map_inv₀, k m, mul_inv, map_mul, eq_inv_of_mul_eq_one_left this.symm]
  · have := bas_τ_ne c 0
    simp only [Derivation.leibniz_inv, smul_eq_mul]
    push_cast; field_simp
end
theorem restriction_to_small_circles_of_end_estimate (ex : PadicExponential) (ev : PlaceValuesAndConjugacy) (ku : KummerTowerGroup) (dl : DL) : RestrictionToSmallCircles := by
  rintro p _ X hp t n ρ _ θ ⟨c0, M0, V, S, d, η, D, rfl, hV, fS, hD, ⟨a, b, hab⟩, hd, hθ, h⟩
  obtain ⟨R, σ, hR, ht, e1, e2, σ1, km, dR⟩ := exists_rootTower_sign_km_logDeriv c0 hab
  have der : ∀ (a b : Qb p) y, t = X.c a + X.c b * y → X.c b * D y = 1 := fun a b y e => by
    rw [← hD, e, c_eq_algebraMap₂ a, map_add, D.map_algebraMap, zero_add, c_eq_algebraMap₂, ← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]
  have nz : ∀ (a b : Qb p) y, t = X.c a + X.c b * y → b ≠ 0 := fun a b y e b0 => by simpa [b0] using der a b y e
  have b0 := nz a b _ ht
  have bc : X.c b ≠ 0 := (map_ne_zero _).2 b0
  have v1 := zpow_mem_and_ev_zpow hV.1 hV.2.1 hV.2.2.2 σ
  rw [← e2] at v1
  have w0 : X.ev V (R 0) ≠ 0 := v1.2 ▸ zpow_ne_zero σ hV.2.2.2
  have v2 : X.ev V (R 0) ^ σ ∈ c0.Z \ {0} := by rw [← (zpow_mem_and_ev_zpow hV.1 v1.1 w0 σ).2, ← e1]; exact hV.2.2
  obtain ⟨δ, δ0, hδ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((eventually_norm_eq_of_ne_zero w0).and ((continuousAt_zpow₀ _ σ (.inl w0)).eventually (eventually_mem_chartDomain_diff_zero c0 v2)))
  refine ⟨δ * ‖b‖, by positivity, fun c M W z r _ hz hW hr => ?_⟩
  have e3 : R 0 = X.c ((z - a) / b) + X.c (r / b) * c.τ 0 := by
    rw [map_div₀, map_div₀, map_sub]; field_simp; linear_combination hz - ht
  have val : ∀ U ∈ c.Y, R 0 ∈ U ∧ X.ev U (R 0) = (z - a) / b + r / b * X.ev U (c.τ 0) := fun U u => by
    have m := mul_mem (c_mem_valuationSubring u.1 (r / b)) u.2.1
    rw [e3, place_ev_add u.1 (c_mem_valuationSubring u.1 _) m, placeValue_const u.1, place_ev_c_mul u.1 _ u.2.1]
    exact ⟨add_mem (c_mem_valuationSubring u.1 _) m, rfl⟩
  have nr : ∀ U ∈ c.Y, ‖X.ev U (R 0)‖ = ‖X.ev V (R 0)‖ ∧ X.ev U (R 0) ^ σ ∈ c0.Z \ {0} := fun U u => hδ (by
    rw [mem_closedBall_iff_norm, ← hW, (val U u).2, (val _ W.2).2, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_div, sub_eq_add_neg]
    refine (mul_le_of_le_one_right (by positivity) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le u.2.2.2.1 (by rw [norm_neg]; exact W.2.2.2.2.1)))).trans ?_
    rwa [div_le_iff₀ (by positivity)])
  have n0 : ∀ U ∈ c.Y, X.ev U (R 0) ≠ 0 := fun U u e => w0 (norm_eq_zero.1 (by rw [← (nr U u).1, e, norm_zero]))
  have i0 : c.Y ⊆ c0.Y0 := fun U u => by
    have := zpow_mem_and_ev_zpow u.1 (val U u).1 (n0 U u) σ
    rw [← e1] at this
    exact ⟨u.1, this.1, this.2 ▸ (nr U u).2⟩
  have fR : ∀ s : X.Au, s (c.τ 0) = c.τ 0 → (∀ a, s (X.c a) = X.c a) → s (R 0) = R 0 := fun s k l => by rw [e3, map_add, map_mul, k, l, l]
  have fT : ∀ s : X.Au, s (c.τ 0) = c.τ 0 → (∀ a, s (X.c a) = X.c a) → s (c0.τ 0) = c0.τ 0 := fun s k l => by rw [e1, map_zpow₀, fR s k l]
  have om : c0.UnramifiedElements ⊆ c.UnramifiedElements := fun f hf U u s hs e => hf U (i0 (Y0_subset_Y u)) s (mem_Fx_insert_Cs_iff.2 ⟨fT s (mem_Fx_insert_Cs_iff.1 hs).1 (mem_Fx_insert_Cs_iff.1 hs).2, (mem_Fx_insert_Cs_iff.1 hs).2⟩) e
  have R0 : R 0 ≠ 0 := e2 ▸ zpow_ne_zero σ (bas_τ_ne c0 0)
  have rb : (R 0)⁻¹ ∈ c.Rb := ⟨fun U u s hs _ => by rw [map_inv₀, fR s (mem_Fx_insert_Cs_iff.1 hs).1 (mem_Fx_insert_Cs_iff.1 hs).2], ‖X.ev V (R 0)‖⁻¹, fun U u =>
    ⟨(inv_mem_and_ev_inv u.1 (val U u).1 (n0 U u)).1, by rw [(inv_mem_and_ev_inv u.1 (val U u).1 (n0 U u)).2, norm_inv, (nr U u).1]⟩⟩
  have rb' : X.c (r / b) * c.τ 0 / R 0 ∈ c.Rb := div_eq_mul_inv _ (R 0) ▸ (boundedUnramifiedSubring₂ c ev hp).mul_mem ((boundedUnramifiedSubring₂ c ev hp).mul_mem (const_mem_boundedUnramified ev hp _) (tau_mem_boundedUnramified ev hp 0)) rb
  obtain ⟨u, hu⟩ := dl p X hp c M R _ _ hR e3 R0 rb
  obtain ⟨q, q1, q2, -, q4, q5, q6⟩ := re_res c0 c M0 M (i0.trans Y0_subset_Y) om
  have qe : ∀ y : Matrix (Fin n) (Fin n) M0.A, (y.map q).map (M.e W) = y.map (M0.e V) := fun y => by
    ext i j; exact (q1 W _).trans (by congr 2; exact Subtype.ext hW)
  refine isChartSolution_of_kummerCocycle_change M ex ev hp t z ρ W θ S (d.map q) (η.map q) (σ * u) (σ * M.j (X.c (r / b) * c.τ 0 / R 0)) (fun s => c0.κ s) fS (by rwa [qe]) ?_ fun s hs => ?_
  · rw [← Matrix.map_mul, qe, qe, smul_mul_assoc, hθ, smul_smul, map_mul, map_intCast, M.ej _ rb']
    congr 1
    have m := mul_mem (c_mem_valuationSubring W.2.1 (r / b)) W.2.2.1
    have k1 : X.ev W t - z = r * X.ev W (c.τ 0) := by
      rw [hz, place_ev_add W.2.1 (c_mem_valuationSubring W.2.1 _) (mul_mem (c_mem_valuationSubring W.2.1 r) W.2.2.1), placeValue_const W.2.1, place_ev_c_mul W.2.1 _ W.2.2.1, add_sub_cancel_left]
    have k2 : (σ : X.Ω) * D (R 0) = X.c (σ / b) := by rw [map_div₀, map_intCast, eq_div_iff bc, mul_assoc, mul_comm _ (X.c b), der a b _ ht, mul_one]
    have k3 : (X.ev W t - z) * X.ev V (D (c0.τ 0) / c0.τ 0) = σ * X.ev W (X.c (r / b) * c.τ 0 / R 0) := by
      rw [dR, k1, k2, ← hW, (div_mem_and_ev_div W.2.1 m (val _ W.2).1 (n0 _ W.2)).2, (div_mem_and_ev_div W.2.1 (c_mem_valuationSubring W.2.1 _) (val _ W.2).1 (n0 _ W.2)).2, placeValue_const W.2.1, place_ev_c_mul W.2.1 _ W.2.2.1]
      ring
    have k4 := congrArg (algebraMap (Qb p) ℂ_[p]) k3
    rw [map_mul, map_mul, map_intCast] at k4
    exact k4
  have sc : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := Fx_antitone Set.subset_union_right hs
  have sa : ∀ a, s.1 (X.c a) = X.c a := fun a => mem_pointwiseFixer_iff_forall.1 sc _ ⟨a, rfl⟩
  have sT := mem_chartGroup_iff_fixes_coord.1 s.2
  have g0 : s.1 ∈ c0.G := mem_chartGroup_iff_fixes_coord.2 (fT s sT sa)
  obtain ⟨h1, h2, h3⟩ := h ⟨s, g0⟩ hs
  have qa : ∀ y : Matrix (Fin n) (Fin n) M0.A, (y.map q).map (s • ·) = (y.map ((⟨s, g0⟩ : c0.G) • ·)).map q := fun y => by
    ext i j; exact (q5 ⟨s, g0⟩ s rfl _).symm
  have si : ∀ y : M.A, s • ((σ : M.A) * y) = σ * s • y := fun y => by
    rw [smul_mul']; congr 1; exact map_intCast (MulSemiringAction.toRingHom c.G M.A s) σ
  refine ⟨?_, ?_, by rw [qa, h1], fun i j => ?_, ?_⟩
  · rw [si, M.j_act ev hp s rb', map_div₀ s.1, map_mul s.1, sa, sT, fR s sT sa]
  · have := hu s sc _ (km _ _ ((ku p X hp c0).1 s g0).1)
    have σ2 : (σ : M.A) * σ = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → M.A) σ1
    rw [map_mul, map_mul, map_intCast, map_intCast] at this
    rw [si, ← mul_smul_comm]
    linear_combination σ * this - M.k (zC p (c0.κ s)) * σ2
  · exact (congrArg norm (q6 _ _).symm).trans_le ((q2 _).trans (h2 i j))
  · have := congrArg (·.map q) h3
    simp only [Matrix.map_mul] at this
    rw [matrix_exp_map_of_norm_le ex hp (chartRing_norm_one_le_one M0) (chartRing_norm_one_le_one M) q q2 (x := (c0.κ s : ℚ_[p]) • η) h2] at this
    rw [qa]
    convert this using 2
    · ext i j; exact (q4 _).symm
    · congr 1; ext i j; exact (q6 _ _).symm
theorem restriction_to_small_circles_of_base : W0 → RestrictionSmallCharts → DL → RestrictionToSmallCircles := fun w _ => restriction_to_small_circles_of_end_estimate w.1 w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.1
end ProPGrothendieck.PadicSimpsonCocycles
