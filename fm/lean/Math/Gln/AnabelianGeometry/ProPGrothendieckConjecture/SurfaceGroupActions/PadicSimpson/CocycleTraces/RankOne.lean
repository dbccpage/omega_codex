import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.RankOneInvariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem norm_eq_one_of_norm_sub_one_lt_one₇ {x : K} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this
theorem ultrametric_norm_add_le_of_le₁₃ {x y : K} {a : ℝ} (h : ‖x‖ ≤ a) (k : ‖y‖ ≤ a) : ‖x + y‖ ≤ a := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
omit [IsUltrametricDist K] in
theorem norm_mul_le_of_le_one_of_le₃ {x y : K} {a : ℝ} (h : ‖x‖ ≤ 1) (k : ‖y‖ ≤ a) : ‖x * y‖ ≤ a := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans k
theorem norm_corner_mul_le_of_diagonal_intertwining {d η : Matrix (Fin 2) (Fin 2) K} {e q : K} {a : ℝ} (a1 : a < 1) (hd : ∀ i j, ‖(d - 1) i j‖ ≤ a) (hη : ∀ i j, ‖η i j‖ ≤ a) (he : ‖e‖ = 1) (hq : q ≠ 0) :
    (!![e, 0; 0, q] * d).det ≠ 0 ∧ ∀ θ : Matrix (Fin 2) (Fin 2) K, θ * (!![e, 0; 0, q] * d) = !![e, 0; 0, q] * d * η → ‖θ 0 1‖ * ‖q‖ ≤ a := by
  have d0 : ‖d 0 0‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one₇ (lt_of_le_of_lt (by simpa using hd 0 0) a1)
  have d1 : ‖d 1 1‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one₇ (lt_of_le_of_lt (by simpa using hd 1 1) a1)
  have d2 : ‖d 0 1‖ ≤ a := by simpa using hd 0 1
  have d3 : ‖d 1 0‖ ≤ a := by simpa using hd 1 0
  have n : ‖d 0 0 * d 1 1 + -(d 0 1 * d 1 0)‖ = 1 := by
    have l : ‖-(d 0 1 * d 1 0)‖ < 1 := by rw [norm_neg]; exact (norm_mul_le_of_le_one_of_le₃ (d2.trans a1.le) d3).trans_lt a1
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_mul, d0, d1, mul_one]; exact l.ne'), norm_mul, d0, d1, mul_one, max_eq_left l.le]
  refine ⟨?_, fun θ h => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two, sub_eq_add_neg (d 0 0 * _), ← norm_pos_iff, norm_mul, n]
    simpa [he] using hq
  · have x := congrFun (congrFun h 0) 0
    have y := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at x y
    have : θ 0 1 * q * (d 0 0 * d 1 1 + -(d 0 1 * d 1 0)) = e * (d 0 0 * (d 0 0 * η 0 1 + d 0 1 * η 1 1) + -d 0 1 * (d 0 0 * η 0 0 + d 0 1 * η 1 0)) := by
      linear_combination d 0 0 * y - d 0 1 * x
    have := congrArg norm this
    rw [norm_mul, n, mul_one, norm_mul] at this
    have d4 := d2.trans a1.le
    exact this ▸ norm_mul_le_of_le_one_of_le₃ he.le (ultrametric_norm_add_le_of_le₁₃ (norm_mul_le_of_le_one_of_le₃ d0.le (ultrametric_norm_add_le_of_le₁₃ (norm_mul_le_of_le_one_of_le₃ d0.le (hη _ _)) (norm_mul_le_of_le_one_of_le₃ d4 (hη _ _)))) (norm_mul_le_of_le_one_of_le₃ (by rwa [norm_neg]) (ultrametric_norm_add_le_of_le₁₃ (norm_mul_le_of_le_one_of_le₃ d0.le (hη _ _)) (norm_mul_le_of_le_one_of_le₃ d4 (hη _ _)))))
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {k : AnnulusChart X} {M : CompletedChartRing k} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {V : X.ValuationRings} {ρ : Qb p} {b : X.Ω} {ε : M.A}
theorem smul_mem_sheet_of_isSheetOverDisc (h : IsSheetOverDisc X t B J V ρ b) (hJ : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {s : X.Au} (a : s ∈ J) {W : X.ValuationRings} (m : W ∈ SheetPlacesOverDisc X t V ρ b) : s • W ∈ SheetPlacesOverDisc X t V ρ b := by
  have := ev_smul_apply_of_fixes_c m.1.1 (mem_Fx_insert_Cs_iff.1 (hJ a)).2 ((h.2.2.2.1 _ m.1.2.2).2.2 W ⟨m.1.1, m.1.2.1, rfl⟩).1
  rw [h.2.2.1 s a] at this
  exact ⟨smul_mem_PP_of_mem_Fx_insert_Cs (hJ a) m.1, this ▸ m.2⟩
theorem chartRing_idempotent_contracting_fixed (h : ChartRingElementCondition t B J k M V ρ b ε) : ε * ε = ε ∧ (∀ a, ‖ε * a‖ ≤ ‖a‖) ∧ ∀ s : k.G, s.1 ∈ J → s • ε = ε := by
  have hJ : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := fun _ hs => (Fx_insert_eq_inf t _).ge ⟨h.1.2.1 hs, h.1.2.2.1.2.2.1 hs⟩
  refine ⟨M.inj fun W => ?_, fun a => (M.nm _ _).2 fun W => ?_, fun s a => smul_eq_self_of_eval_invariant M (h.1.2.2.1.2.2.1 a) fun U W e => ?_⟩
  · by_cases m : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · simp [(h.2 W).1 m]
    · simp [(h.2 W).2 m]
  · by_cases m : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · simpa [(h.2 W).1 m] using re_e_le M W a
    · simp [(h.2 W).2 m]
  · by_cases m : U.1 ∈ SheetPlacesOverDisc X t V ρ b
    · rw [(h.2 U).1 m, (h.2 W).1 (e ▸ smul_mem_sheet_of_isSheetOverDisc h.1.1 hJ a m)]
    · rw [(h.2 U).2 m, (h.2 W).2 fun n => m (by simpa [e] using smul_mem_sheet_of_isSheetOverDisc h.1.1 hJ (inv_mem a) n)]
theorem exists_unit_trivialising_rankOne_on_sheet (w : W0) (ck : CircleChartsWithDerivation) (re : RestrictionSmallCharts) (he : FieldOnChart₂) (hu : FirstAuxiliaryReduction) (hf : FieldNaturality) (sg : LevelZeroOnSheet) (ge : CircleLineUnitGenerator) (hp : p ≠ 2) {ψ f : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, f s; 0, 1])
    (i : ChartRingElementCondition t B J k M V ρ b ε) {z : Qb p} (g : k.g = Polynomial.X) (e : t = X.c z + X.c ρ * k.τ 0) (y : k.Y ⊆ X.PP t Bᶜ) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ (p : ℝ)⁻¹)
    (n : ∀ W ∈ SheetPlacesOverDisc X t V ρ b, ‖ρ‖ * ‖th X t (fun s => !![ψ s]) W 0 0‖ ≤ δ) :
    ∃ (φ : M.A) (u : M.Aˣ), ModelElementCondition k M φ ∧ ‖φ‖ ≤ δ ∧ (∀ W, ‖M.e W u‖ = 1) ∧ ∀ s : k.G, s.1 ∈ J → ε * (M.k (ψ s) * s • u.1) = ε * u * exp ((k.κ s : ℚ_[p]) • φ) := by
  have ex := w.1
  have ev := w.2.2.2.2.2.2.1
  have hJ := i.1.2.1
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨oj, cc⟩ := ((re p X hp).2.1 t B J _ _ (isUnramifiedContinuousRep_character h) hJ).2 k M (Y0_subset_Y.trans y) ⟨z, ρ, .inl e⟩
  obtain ⟨d, η, S, so, st, hd, q⟩ := he p X hp k M J _ _ oj cc
  have dn : ∀ W, ‖M.e W (d.1 0 0)‖ = 1 := fun W => norm_eq_one_of_norm_sub_one_lt_one₇ (lt_of_le_of_lt (by simpa using re_e_le M W ((d.1 - 1) 0 0)) (hd 0 0))
  have v : ∀ W : k.Y, M.e W (η 0 0) = ((X.ev W t - z : Qb p) : ℂ_[p]) * th X t (fun s => !![ψ s]) W 0 0 := fun W => by
    have dz : M.e W (d.1 0 0) ≠ 0 := norm_pos_iff.1 (by rw [dn]; exact one_pos)
    have := smul_higgsField_mul_eq_of_solution M hp ck hu (isUnramifiedContinuousRep_character h) g e W (y W.2) st.1 (d := d.1) (by simpa using dz) fun s a => (q s a).2
    have := congrFun (congrFun this 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] at this
    exact mul_left_cancel₀ dz (by linear_combination -this)
  have fx : ∀ s : k.G, s.1 ∈ J → s • η 0 0 = η 0 0 := fun s a => smul_eq_self_of_eval_invariant M (h.2.2.1 a) fun U W r => by
    have := ev_smul_apply_of_fixes_c U.2.1 (mem_Fx_Cs_iff.1 (h.2.2.1 a)) (y U.2).2.1
    rw [mem_Fx_singleton_iff.1 (hJ a)] at this
    rw [v, v, r, this, higgsField_character_smul_place h hp hf hJ a (y U.2)]
  obtain ⟨φ, gf, eφ, nφ⟩ := ((sg p X hp k M t B J V ρ b).2 ε i).1 (η 0 0) fun s a => by rw [fx s a]
  have nφ : ‖φ‖ ≤ δ := nφ.trans <| (M.nm _ _).2 fun W => by
    by_cases m : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · have r : ‖X.ev W t - z‖ = ‖ρ‖ := (((ck p X hp t h.1).2.2 k z ρ g e).2.2.1.le W.2).2.2
      rw [map_mul, (i.2 W).1 m, one_mul, v, norm_mul, PadicComplex.norm_extends, r]; exact n W m
    · simpa [(i.2 W).2 m] using d0
  have E := exp_kummerCocycle_smul_cocycle M ex hp gf (nφ.trans d1)
  have E' := exp_kummerCocycle_smul_cocycle M ex hp (φ := -φ) (fun s a => by rw [smul_neg, gf s a]) (by rw [norm_neg]; exact nφ.trans d1)
  have En : ∀ s : k.G, ‖exp ((k.κ s : ℚ_[p]) • -φ) - 1‖ < 1 := fun s =>
    ((E' s).1.trans (by rw [norm_neg]; exact (mul_le_of_le_one_left (norm_nonneg _) (k.κ s).2).trans (nφ.trans d1))).trans_lt p1
  have Ew : ∀ (s : k.G) W, ‖M.e W (exp ((k.κ s : ℚ_[p]) • -φ))‖ = 1 := fun s W => norm_eq_one_of_norm_sub_one_lt_one₇ (lt_of_le_of_lt (by simpa using re_e_le M W (exp ((k.κ s : ℚ_[p]) • -φ) - 1)) (En s))
  refine (ge p X hp k M t B J V ρ b ε (fun s => M.k (ψ s) * exp ((k.κ s : ℚ_[p]) • -φ)) (d.1 0 0) S g i ⟨fun s s' a a' => ?_, fun γ γ0 => ?_⟩ st.1 so
    (fun W => ⟨dn W, fun s a => by rw [map_mul, M.ek, norm_mul, norm_rankOne_character_eq_one h ev hp hJ a, Ew, mul_one]⟩) fun s a => ?_).elim fun u ⟨u1, u2⟩ =>
    ⟨φ, u, gf, nφ, u1, fun s a => by linear_combination exp ((k.κ s : ℚ_[p]) • φ) * u2 s a - ε * M.k (ψ s) * s • u.1 * (E s).2.1⟩
  · ext i j; fin_cases i; fin_cases j
    have := (E' s').2.2 s (h.2.2.1 a)
    simp only [Subgroup.coe_mul] at this
    simp [Matrix.mul_apply, (character_mul_and_cocycle_mul h a a').1, smul_chartRing_const_eq_self M (h.2.2.1 a), -smul_neg, this]
    ring
  · obtain ⟨T, a1, a2, a3⟩ := cc.2 γ γ0
    obtain ⟨x, x1, x2⟩ := exists_norm_kummerCocycle_le_of_fixes ev hp k γ0
    refine ⟨insert x T, Set.insert_subset x1 a1, a2.insert x, fun s a i j => ?_⟩
    fin_cases i; fin_cases j
    have b1 : ‖M.k (ψ s) - 1‖ ≤ γ := by simpa using a3 s ⟨a.1, (mem_Fx_insert_iff.1 a.2).2⟩ 0 0
    have b2 : ‖exp ((k.κ s : ℚ_[p]) • -φ) - 1‖ ≤ γ := (E' s).1.trans ((mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_neg]; linarith)).trans (x2 s s.2 (mem_Fx_insert_iff.1 a.2).1))
    have : ‖(M.k (ψ s) - 1) * exp ((k.κ s : ℚ_[p]) • -φ) + (exp ((k.κ s : ℚ_[p]) • -φ) - 1)‖ ≤ γ := (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ((M.nm _ _).2 fun W => (Ew s W).le)).trans b1)) b2
    convert this using 2
    simp [-smul_neg]; ring
  · obtain ⟨-, -, b1, b2⟩ := q s ((Fx_union_eq_inf S _).ge ⟨a.2, h.2.2.1 a.1⟩)
    have b2 := congrFun (congrFun b2 0) 0
    have b3 := exp_matrix_fin_one_apply ex hp (chartRing_norm_one_le M) ((k.κ s : ℚ_[p]) • η) (b1 0 0)
    have b4 := mul_exp_eq_mul_exp_of_mul_eq ex hp (chartRing_norm_one_le M) (ε := ε) (by rw [mul_smul_comm, mul_smul_comm, eφ]) ((norm_kummerCocycle_smul_le M s φ).trans (nφ.trans d1)) (b1 0 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, b3, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_fin_one] at b2
    linear_combination ε * exp ((k.κ s : ℚ_[p]) • -φ) * b2 - d.1 0 0 * exp ((k.κ s : ℚ_[p]) • -φ) * b4 + ε * d.1 0 0 * (E s).2.1
end
theorem rank_one_trace_of_circle_charts (w : W0) (ck : CircleChartsWithDerivation) (re : RestrictionSmallCharts) (he : FieldOnChart₂) (hu : FirstAuxiliaryReduction) (hf : FieldNaturality) (sg : LevelZeroOnSheet) (ge : CircleLineUnitGenerator) : GG := by
  intro p _ X hp t B J V ρ b ψ f sh hJ h f1 n W m
  have ex := w.1
  have ev := w.2.2.2.2.2.2.1
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, g, e⟩ := (ck p X hp t h.1).2.1 (X.ev W t - ρ) ρ sh.1
  obtain ⟨M⟩ := w.2.2.2.2.2.2.2.2.2.2.2.2.1 p X hp k
  have y := ((ck p X hp t h.1).2.2 k _ ρ g e).2.2.1
  have z : ‖X.ev W t - ρ - X.ev V t‖ ≤ ‖ρ‖ := by
    rw [sub_right_comm, sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₁₃ (mem_closedBall_iff_norm.1 m.1.2.2) (norm_neg _).le
  have yb : k.Y ⊆ X.PP t Bᶜ := y.le.trans <| PP_mono fun x hx => (sh.2.2.2.1 x (mem_closedBall_iff_norm.2 (by
    simpa using ultrametric_norm_add_le_of_le₁₃ (le_of_eq hx) z))).1
  have mW : W ∈ k.Y := y.ge ⟨m.1.1, m.1.2.1, by simp⟩
  obtain ⟨ε, i⟩ := (sg p X hp k M t B J V ρ b).1 ⟨sh, hJ, rankOneTrace_rc0 h, _, ρ, z, le_rfl, e⟩
  obtain ⟨ε2, εn, εf⟩ := chartRing_idempotent_contracting_fixed i
  have d1 : ∀ j : ℕ, ((p : ℝ) ^ (j + 1))⁻¹ ≤ (p : ℝ)⁻¹ := fun j => inv_anti₀ (by positivity) (le_self_pow₀ p1.le j.succ_ne_zero)
  have d2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  obtain ⟨φ, u, gf, nφ, u1, u2⟩ := exists_unit_trivialising_rankOne_on_sheet w ck re he hu hf sg ge hp h i g e yb (δ := ((p : ℝ) ^ 12)⁻¹) (by positivity) (d1 11) fun U a => by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact n U a
  obtain ⟨oj, cc⟩ := ((re p X hp).2.1 t B J _ _ h hJ).2 k M (Y0_subset_Y.trans yb) ⟨_, ρ, .inl e⟩
  have E := exp_kummerCocycle_smul_cocycle M ex hp gf (nφ.trans (d1 11))
  obtain ⟨q, nq⟩ : ∃ q : ℂ_[p], ‖q‖ = ((p : ℝ) ^ 12)⁻¹ := ⟨zC p (p ^ 12), by rw [norm_zC₂, norm_pow, PadicInt.norm_p, inv_pow]⟩
  have nb : ∀ a : M.A, ‖ε * (u⁻¹.1 * a * M.k q)‖ ≤ ‖a‖ * ((p : ℝ) ^ 12)⁻¹ := fun a => (εn _).trans <| (M.nm _ _).2 fun U => by
    rw [map_mul, map_mul, map_units_inv, M.ek, norm_mul, norm_mul, norm_inv, u1, inv_one, one_mul, nq]
    exact mul_le_mul_of_nonneg_right (re_e_le M U a) (by positivity)
  refine (((sg p X hp k M t B J V ρ b).2 ε i).2.2 2 (fun s => !![exp ((k.κ s : ℚ_[p]) • φ), ε * (u⁻¹.1 * M.k (f s) * M.k q); 0, 1]) ((p : ℝ) ^ 12)⁻¹ (by positivity)
    (inv_mul_cancel₀ (by positivity)).le ⟨fun s s' a a' => ?_, fun γ γ0 => ?_⟩ fun s a i j => ?_).elim fun d ⟨η, b1, b2⟩ => ?_
  rotate_right
  · have r : (p : ℝ) ^ 6 * ((p : ℝ) ^ 12)⁻¹ ≤ (p : ℝ)⁻¹ := le_of_eq_of_le (by field_simp) (d1 5)
    have eW := (i.2 ⟨W, mW⟩).1 m
    obtain ⟨c1, c2⟩ := norm_corner_mul_le_of_diagonal_intertwining (d := d.map (M.e ⟨W, mW⟩)) (η := η.map (M.e ⟨W, mW⟩)) (q := q) d2
      (fun i j => le_trans (by rw [← Matrix.map_one _ (map_zero (M.e ⟨W, mW⟩)) (map_one _), ← Matrix.map_sub _ (map_sub _)]; exact re_e_le M _ _) ((b1 i j).1.trans r))
      (fun i j => (re_e_le M _ _).trans ((b1 i j).2.1.trans r)) (u1 ⟨W, mW⟩) (norm_pos_iff.1 (by rw [nq]; positivity))
    have eD : (ε • (!![u.1, 0; 0, M.k q] * d)).map (M.e ⟨W, mW⟩) = !![M.e ⟨W, mW⟩ u, 0; 0, q] * d.map (M.e ⟨W, mW⟩) := by
      ext i j; fin_cases i <;> simp [eW, M.ek, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    obtain ⟨S, -, hS, sj⟩ := oj.2
    have := smul_higgsField_mul_eq_of_solution M hp ck hu h g e ⟨W, mW⟩ (yb mW) hS (d := ε • (!![u.1, 0; 0, M.k q] * d)) (η := η) (eD ▸ c1) fun s a => by
      have a' : s.1 ∈ J := sj ⟨s.2, a⟩
      have cs := h.2.2.1 a'
      refine ⟨Matrix.ext fun i j => (b1 i j).2.2 s cs, fun i j => (norm_kummerCocycle_smul_le M _ _).trans ((b1 i j).2.1.trans r), ?_⟩
      rw [smul_mul_assoc, mul_assoc, ← mul_smul_comm ε _ (d * _), ← b2 s a']
      ext i j; fin_cases i <;> simp [Matrix.mul_apply, εf s a', smul_chartRing_const_eq_self M cs, Matrix.vecMul, dotProduct]
      · linear_combination s • d 0 j * u2 s a' - M.k (f s) * M.k q * s • d 1 j * (u.1 * u⁻¹.1 * ε2 + ε * u.mul_inv)
      · ring
    rw [Matrix.map_mul, eD] at this
    have := c2 _ this
    rw [sub_sub_cancel, Matrix.smul_apply, smul_eq_mul, norm_mul, PadicComplex.norm_extends, nq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at this
    exact this.trans (mul_le_of_le_one_left (by positivity) d2.le)
  · have := (E s').2.2 s (h.2.2.1 a)
    have i1 : s • u.1 * s • u⁻¹.1 = 1 := by rw [← smul_mul', u.mul_inv, smul_one]
    simp only [Subgroup.coe_mul] at this
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, (character_mul_and_cocycle_mul h a a').2, smul_chartRing_const_eq_self M (h.2.2.1 a), this, εf s a]
    linear_combination M.k (f s') * M.k q * (u⁻¹.1 * s • u⁻¹.1 * u2 s a - ε * u⁻¹.1 * M.k (ψ s) * i1 + ε * exp ((k.κ s : ℚ_[p]) • φ) * s • u⁻¹.1 * u.mul_inv)
  · obtain ⟨T, a1, a2, a3⟩ := cc.2 γ γ0
    obtain ⟨x, x1, x2⟩ := exists_norm_kummerCocycle_le_of_fixes ev hp k γ0
    refine ⟨insert x T, Set.insert_subset x1 a1, a2.insert x, fun s a i j => ?_⟩
    have b1 : ‖M.k (f s)‖ ≤ γ := by simpa using a3 s ⟨a.1, (mem_Fx_insert_iff.1 a.2).2⟩ 0 1
    have b2 := (E s).1.trans ((mul_le_of_le_one_right (norm_nonneg _) (nφ.trans ((d1 11).trans d2.le))).trans (x2 s s.2 (mem_Fx_insert_iff.1 a.2).1))
    have b3 := (nb _).trans ((mul_le_of_le_one_right (norm_nonneg _) ((d1 11).trans d2.le)).trans b1)
    fin_cases i <;> fin_cases j <;> simp [b2, b3, γ0.le]
  · have b2 := (E s).1.trans ((mul_le_of_le_one_left (norm_nonneg _) (k.κ s).2).trans nφ)
    have b3 := (nb _).trans (mul_le_of_le_one_left (by positivity) ((M.k_norm _).trans (f1 s a)))
    refine (εn _).trans ?_
    fin_cases i <;> fin_cases j <;> simp [b2, b3]
theorem rank_one_trace_of_base : W0 → RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → FieldNaturality → LevelZeroOnSheet → CircleLineUnitGenerator → GG := fun w => rank_one_trace_of_circle_charts w (circle_charts_with_derivation_of_base w)
end ProPGrothendieck.PadicSimpsonCocycles
