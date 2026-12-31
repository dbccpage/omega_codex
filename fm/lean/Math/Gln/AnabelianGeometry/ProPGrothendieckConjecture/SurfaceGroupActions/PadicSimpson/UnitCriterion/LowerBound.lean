import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.RankOneInvariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.Solution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {f : X.Au → ℂ_[p]}
theorem rc_unipotent_of_additive_entry {n : ℕ} {r : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J r) {i j : Fin n} (d : i ≠ j) (e : ∀ s, r s i j = f s)
    (a : ∀ s ∈ J, ∀ s' ∈ J, f (s * s') = f s' + f s) : IsUnramifiedContinuousRep X t B J fun s => !![1, f s; 0, 1] := by
  have o : ∀ s, r s = 1 → !![1, f s; 0, 1] = 1 := fun s q => by
    rw [← e, q, Matrix.one_apply_ne d, Matrix.one_fin_two]
  refine ⟨h.1, h.2.1, h.2.2.1, o _ h.2.2.2.1, fun s m s' m' => by simp [a s m s' m'], fun ε k => ?_, fun V m s u v => ?_⟩
  · obtain ⟨S, u, v⟩ := h.2.2.2.2.2.1 ε k
    refine ⟨S, u, fun s m => ⟨(v s m).1, fun x y => ?_⟩⟩
    have := (v s m).2 i j
    rw [Matrix.sub_apply, Matrix.one_apply_ne d, sub_zero, e] at this
    fin_cases x <;> fin_cases y <;> simp [this, k.le]
  · exact ⟨(h.2.2.2.2.2.2 V m s u v).1, o _ (h.2.2.2.2.2.2 V m s u v).2⟩
theorem exists_norm_bound_of_rc_unipotent (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J fun s => !![1, f s; 0, 1]) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) : ∃ δ, ∀ s ∈ J, ‖f s‖ ≤ δ := by
  obtain ⟨S, hS, b⟩ := h.2.2.2.2.2.1 1 one_pos
  refine ⟨∑ m ∈ Finset.range ((X.PointwiseFixingSubgroup S).relIndex J + 1), ‖(m : ℂ_[p])‖⁻¹, fun s a => ?_⟩
  obtain ⟨n, n0, n1, m⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (finiteIndex_Fx_subgroupOf ev hp h.1 hJ hS).index_ne_zero a
  have e : ∀ n : ℕ, f (s ^ n) = n * f s := fun n => by
    induction n with
    | zero => simpa using congrFun (congrFun h.2.2.2.1 0) 1
    | succ n ih => rw [pow_succ, (character_mul_and_cocycle_mul (ψ := fun _ => 1) h (pow_mem a n) a).2, ih]; push_cast; ring
  have l : ‖(n : ℂ_[p])‖ * ‖f s‖ ≤ 1 := by simpa [e] using (b _ ((Fx_union_eq_inf S _).ge ⟨m.1, h.2.2.1 m.2⟩)).2 0 1
  refine le_trans ?_ (Finset.single_le_sum (f := fun m : ℕ => ‖(m : ℂ_[p])‖⁻¹) (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le n1)))
  rwa [← one_div, le_div_iff₀' (norm_pos_iff.2 (Nat.cast_ne_zero.2 n0.ne'))]
theorem exp_eq_one_add_of_mul_self_eq_zero {A : Type} [Ring A] [Algebra ℚ_[p] A] [TopologicalSpace A] [IsTopologicalRing A] {x : A} (h : x * x = 0) : exp x = 1 + x := by
  rw [exp_eq_tsum ℚ_[p]]
  show ∑' n : ℕ, _ = _
  rw [tsum_eq_sum (s := Finset.range 2) fun n m => ?_]
  · simp [Finset.sum_range_succ]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by simp at m; omega⟩
    rw [pow_add, sq, h, mul_zero, smul_zero]
variable {c : AnnulusChart X} {M : CompletedChartRing c} {V : X.ValuationRings} {ρ z : Qb p} {b : X.Ω} {ε : M.A}
theorem smul_eq_self_of_ci (h : ChartRingElementCondition t B J c M V ρ b ε) {s : c.G} (hs : s.1 ∈ J) : s • ε = ε := M.inj fun W => by
  by_cases k : W.1 ∈ SheetPlacesOverDisc X t V ρ b
  · rw [(h.2 W).1 k]; exact (eval_smul_idempotent_eq_one_or_zero h s W).1 (smul_mem_sheet_of_mem_sheetGroup h.1 (J.inv_mem hs) k)
  · rw [(h.2 W).2 k]; exact (eval_smul_idempotent_eq_one_or_zero h s W).2 fun k' => k (by simpa using smul_mem_sheet_of_mem_sheetGroup h.1 hs k')
theorem mul_eq_mul_iff_eval_eq_on_sp (h : ChartRingElementCondition t B J c M V ρ b ε) {x y : M.A} : ε * x = ε * y ↔ ∀ W : c.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b → M.e W x = M.e W y :=
  ⟨fun e W k => by simpa [(h.2 W).1 k] using congrArg (M.e W) e, fun e => M.inj fun W => by
    by_cases k : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · rw [map_mul, map_mul, e W k]
    · rw [map_mul, map_mul, (h.2 W).2 k, zero_mul, zero_mul]⟩
theorem mem_pp_compl_of_cj (h : IsChartInSheetDisc t B J c V ρ b) {W : X.ValuationRings} (m : W ∈ c.Y) : W ∈ X.PP t Bᶜ :=
  ⟨m.1, (mem_placesOver_closedBall_of_mem_chartPlaces h m).2.1, (h.1.2.2.2.1 _ (mem_placesOver_closedBall_of_mem_chartPlaces h m).2.2).1⟩
theorem exists_coboundary_with_value_cr_on_sp (w : W0) (hp : p ≠ 2) (re : RestrictionSmallCharts) (hu : FirstAuxiliaryReduction) (sg : LevelZeroOnSheet) (h : ChartRingElementCondition t B J c M V ρ b ε) (r : IsUnramifiedContinuousRep X t B J fun s => !![1, f s; 0, 1]) (g : c.g = Polynomial.X)
    (e : t = X.c z + X.c ρ * c.τ 0) {δ : ℝ} (n : ∀ s ∈ J, ‖f s‖ ≤ δ) : ∃ a β : M.A, ‖a‖ ≤ p ^ 6 * δ ∧ ModelElementCondition c M β ∧
    (∀ s : c.G, s.1 ∈ J → ε * M.k (f s) = ε * (s • a - a + (c.κ s : ℚ_[p]) • β)) ∧ ∀ W : c.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b → M.e W β = ((X.ev W t - z : Qb p) : ℂ_[p]) * cr X t 1 f W := by
  have q : ∀ s, (!![1, f s; 0, 1] : Matrix _ _ _).map M.k = !![1, M.k (f s); 0, 1] := fun s => by ext i j; fin_cases i <;> fin_cases j <;> simp
  have cc := (((re p X hp).2.1 t B J _ _ r h.1.2.1).2 c M (fun _ m => mem_pp_compl_of_cj h.1 (Y0_subset_Y m)) ⟨z, ρ, .inl e⟩).2
  simp only [q] at cc
  obtain ⟨a, β, a1, -, a3, a4⟩ := ((sg p X hp c M t B J V ρ b).2 ε h).2.1 (fun s => M.k (f s)) δ cc fun s m =>
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_chartRingElementCondition h)).trans ((M.k_norm _).trans (n s m)))
  refine ⟨a, β, a1, a3, a4, fun W k => ?_⟩
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨x, -, hx⟩ := exists_norm_kummerCocycle_le_of_fixes w.ev hp c (δ := (p : ℝ)⁻¹ / (‖β‖ + 1)) (by positivity)
  obtain ⟨S, hS, u⟩ := r.2.2.2.2.2.1 1 one_pos
  have := smul_higgsField_mul_eq_of_solution M hp (circle_charts_with_derivation_of_base w) hu r g e W (mem_pp_compl_of_cj h.1 W.2) (S := insert x S) (d := !![ε, -(ε * a); 0, ε]) (η := !![0, β; 0, 0]) (hS.insert x)
    (by simp [Matrix.det_fin_two, (h.2 W).1 k]) fun s m => by
      have m1 : s.1 ∈ J := (u s (Fx_antitone (Set.union_subset_union_left _ (Set.subset_insert _ _)) m)).1
      have m2 := hx s s.2 (mem_pointwiseFixer_iff_forall.1 m x (.inl (.inl rfl)))
      refine ⟨?_, fun i j => ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [a3 s (r.2.2.1 m1)]
      · have : ‖(c.κ s : ℚ_[p]) • β‖ ≤ (p : ℝ)⁻¹ := (norm_smul_le _ _).trans (by
          rw [le_div_iff₀ (by positivity)] at m2
          exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) m2)
        fin_cases i <;> fin_cases j <;> simp [this]
      · rw [exp_eq_one_add_of_mul_self_eq_zero (p := p) (by ext i j; fin_cases i <;> fin_cases j <;> simp), q]
        have := a4 s m1
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_self_of_ci h m1, smul_mul']
        rw [← mul_smul_comm]
        linear_combination this
  have e0 := congrFun (congrFun this 0) 0
  have e1 := congrFun (congrFun this 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_add, map_mul, map_neg, map_zero, (h.2 W).1 k] at e0 e1
  show _ = _ * th X t (fun s => !![1, f s; 0, 1]) W 0 1
  linear_combination -e1 - M.e W a * e0
theorem isUnit_of_norm_eval_lower_bound (w : W0) (hp : p ≠ 2) (fx : FX) (g : c.g = Polynomial.X) {U : M.A} (hU : ModelElementCondition c M U) {η : ℝ} (h0 : 0 < η) (y : Qb p)
    (l : ∀ W : c.Y, X.ev W (c.τ 0) ≠ y → η ≤ ‖M.e W U‖) : IsUnit U := by
  have pt : ∀ (x : ℂ_[p]) (δ : ℝ), ‖x‖ = 1 → 0 < δ → ∃ W : c.Y, X.ev W (c.τ 0) ≠ y ∧ ‖X.ev W (c.τ 0) - x‖ < δ := fun x δ hx d => by
    obtain ⟨_, m, ⟨v, rfl⟩, n⟩ := Metric.dense_iff.1 (Dense.sdiff_singleton (UniformSpace.Completion.denseRange_coe (α := Qb p) : DenseRange ((↑) : Qb p → ℂ_[p])) (y : ℂ_[p])) x _ (lt_min d one_pos)
    rw [mem_ball_iff_norm, lt_min_iff] at m
    obtain ⟨W, a1, a2, a3⟩ := placesOver_point_nonempty (c := c) w.ev hp v
    have a3 : X.ev W (c.τ 0) = v := a3
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (v : ℂ_[p]) - x) (y := x) (by rw [hx]; exact m.2.ne)
    rw [sub_add_cancel, hx, max_eq_right m.2.le, PadicComplex.norm_extends] at this
    exact ⟨⟨W, a1, a2, by rw [chart_domain_eq_unit_circle c g, a3]; exact this⟩, by rw [a3]; rintro rfl; exact n rfl, by rw [a3]; exact m.1⟩
  have u0 : U ≠ 0 := by
    rintro rfl
    obtain ⟨W, a, -⟩ := pt 1 1 norm_one one_pos
    exact absurd (l W a) (by simpa using h0)
  obtain ⟨L, u, a1, a2, -⟩ := ((fx p X hp c M).2 g U hU).2 u0
  rcases L with _ | ⟨x, L⟩
  · rw [a2]; simp
  rw [List.map_cons, List.prod_cons, mul_assoc] at a2
  generalize (L.map _).prod * u.1 = R at a2
  obtain ⟨W, a, k⟩ := pt x (η / (‖R‖ + 1)) (a1 x (by simp)) (by positivity)
  have := l W a
  rw [a2, map_mul, map_sub, M.ek, M.ej _ tau_zero_mem_Rb, norm_mul] at this
  rw [lt_div_iff₀ (by positivity)] at k
  have := norm_e_le_norm M W R
  nlinarith [norm_nonneg ((X.ev W (c.τ 0) : ℂ_[p]) - x)]
end
end ProPGrothendieck.PadicSimpsonCocycles
