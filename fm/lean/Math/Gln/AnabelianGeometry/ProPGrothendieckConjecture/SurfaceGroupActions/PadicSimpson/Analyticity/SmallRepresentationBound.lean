import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem det_ne_zero_and_exists_integral_conj {n C : Type} [Fintype n] [DecidableEq n] [NormedField C] [IsUltrametricDist C] [CompleteSpace C] (D H : Matrix n n C) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (h : ∀ i j, ‖(D - 1) i j‖ ≤ q) (k : ∀ i j, ‖H i j‖ ≤ 1) : D.det ≠ 0 ∧ ∃ θ : Matrix n n C, θ * D = D * H ∧ ∀ i j, ‖θ i j‖ ≤ 1 := by
  have key : ∀ D H : Mx n C, ‖D - 1‖ < 1 → ‖H‖ ≤ 1 → IsUnit D ∧ ∃ θ : Mx n C, θ * D = D * H ∧ ‖θ‖ ≤ 1 := fun D H h k => by
    rw [norm_sub_rev] at h
    obtain ⟨u, rfl⟩ : IsUnit D := ⟨Units.oneSub _ h, sub_sub_cancel _ _⟩
    refine ⟨u.isUnit, u * H * u⁻¹.1, by simp, ?_⟩
    have e : u * H * u⁻¹.1 = u * H + u * H * u⁻¹.1 * (1 - u) := by simp [mul_sub]
    have u1 : ‖u.1‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (1 : Mx n C) (u - 1)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this.trans (max_le (Mx.one_le norm_one.le) h.le)
    have := IsUltrametricDist.norm_add_le_max (u * H) (u * H * u⁻¹.1 * (1 - u))
    rw [← e, le_max_iff] at this
    rcases this with t | t
    · exact t.trans ((norm_mul_le _ _).trans (mul_le_one₀ u1 (norm_nonneg _) k))
    · nlinarith [norm_mul_le (u * H * u⁻¹.1) (1 - u), norm_nonneg (u * H * u⁻¹.1)]
  obtain ⟨a, θ, b, c⟩ := key D H (((Mx.le_iff _ q0).2 h).trans_lt q1) ((Mx.le_iff _ zero_le_one).2 k)
  exact ⟨((Matrix.isUnit_iff_isUnit_det D).1 a).ne_zero, θ, b, fun i j => (Mx.ent θ i j).trans c⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au}
theorem smul_mem_sp_of_sh_of_le_fx {V W : X.ValuationRings} {r : Qb p} {b : X.Ω} (h : IsSheetOverDisc X t B J V r b) (j1 : J ≤ X.PointwiseFixingSubgroup {t}) (j2 : J ≤ X.PointwiseFixingSubgroup X.ConstantField₃) {s : X.Au} (hs : s ∈ J) (w : W ∈ SheetPlacesOverDisc X t V r b) : s • W ∈ SheetPlacesOverDisc X t V r b := by
  have g : ∀ a, s (X.c a) = X.c a := fun a => mem_Fx_iff_forall_apply_eq.1 (j2 hs) _ ⟨a, rfl⟩
  refine ⟨smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (j1 hs) t rfl, g⟩) w.1, ?_⟩
  have := ev_smul_apply_of_fixes_c w.1.1 g ((h.2.2.2.1 _ w.1.2.2).2.2 W ⟨w.1.1, w.1.2.1, rfl⟩).1
  rw [h.2.2.1 s hs] at this
  rw [this]; exact w.2
theorem field_bounded_of_small_rep (hp : p ≠ 2) (mo : CompletedChartRingExists) (ck : CircleChartsWithDerivation) (re : RestrictionSmallCharts) (hu : FirstAuxiliaryReduction) (sg : LevelZeroOnSheet) (r0 : IsUnramifiedContinuousRep X t B J (n := 0) 1) (j1 : J ≤ X.PointwiseFixingSubgroup {t}) {V : X.ValuationRings} (hV : V ∈ X.PP t Bᶜ) :
    ∃ M : ℝ, ∀ n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → (∀ s ∈ J, ∀ i j, ‖(ρ s - 1) i j‖ ≤ ((p : ℝ) ^ 12)⁻¹) → ∀ i j, ‖th X t ρ V i j‖ ≤ M := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨r, b, sh⟩ := ((re p X hp).2.1 t B J 0 1 r0 j1).1 V hV
  obtain ⟨c, cg, ct⟩ := (ck p X hp t r0.1).2.1 (X.ev V t - r) r sh.1
  obtain ⟨-, y0, y1, -, hd⟩ := (ck p X hp t r0.1).2.2 c _ r cg ct
  obtain ⟨M⟩ := mo p X hp c
  have vy : V ∈ c.Y := by rw [y1]; exact ⟨hV.1, hV.2.1, by simp⟩
  have cj : IsChartInSheetDisc t B J c V r b := ⟨sh, j1, r0, _, r, by simp, le_rfl, ct⟩
  obtain ⟨ε, ci⟩ := (sg p X hp c M t B J V r b).1 cj
  have ys : c.Y0 ⊆ X.PP t Bᶜ := by
    rw [y0, y1]
    refine PP_mono fun w hw => (sh.2.2.2.1 w ?_).1
    rw [mem_closedBall_iff_norm, show w - X.ev V t = w - (X.ev V t - r) + -r by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_of_eq hw) (by simp))
  have en : ‖ε‖ ≤ 1 := (M.nm _ _).2 fun W => by
    by_cases w : W.1 ∈ SheetPlacesOverDisc X t V r b
    · rw [(ci.2 W).1 w, norm_one]
    · rw [(ci.2 W).2 w]; simp
  have ef : ∀ s : c.G, s.1 ∈ J → s • ε = ε := fun s hs => M.inj fun W => by
    rw [M.eq s ⟨_, smul_mem_Y_of_mem_G s⁻¹.2 W.2⟩ W _ (smul_inv_smul s.1 W.1).symm]
    by_cases w : W.1 ∈ SheetPlacesOverDisc X t V r b
    · rw [(ci.2 W).1 w, (ci.2 _).1 (smul_mem_sp_of_sh_of_le_fx sh j1 r0.2.2.1 (inv_mem hs) w)]; simpa only [map_one] using galois_smul_zC (X.res s) 1
    · rw [(ci.2 W).2 w, (ci.2 _).2 fun a => w (by simpa using smul_mem_sp_of_sh_of_le_fx sh j1 r0.2.2.1 hs a)]; simpa only [map_zero] using galois_smul_zC (X.res s) 0
  refine ⟨‖r‖⁻¹, fun n ρ rc sm => ?_⟩
  obtain ⟨d, η, h1, h2⟩ := ((sg p X hp c M t B J V r b).2 ε ci).2.2 n _ ((p : ℝ) ^ 12)⁻¹ (by positivity) (by rw [inv_mul_cancel₀ (by positivity)])
    (((re p X hp).2.1 t B J n ρ rc j1).2 c M ys ⟨_, _, .inl ct⟩).2 fun s hs i j => by
      have : (ρ s).map M.k - 1 = (ρ s - 1).map M.k := by rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
      rw [this]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) en).trans ((M.k_norm _).trans (sm _ hs i j)))
  have q : (p : ℝ) ^ 6 * ((p : ℝ) ^ 12)⁻¹ ≤ (p : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]; exact pow_le_pow_right₀ p1.le (by omega)
  have q1 := inv_lt_one_of_one_lt₀ p1
  let W : c.Y := ⟨V, vy⟩
  obtain ⟨dt, θ, e1, e2⟩ := det_ne_zero_and_exists_integral_conj (d.map (M.e W)) (η.map (M.e W)) (by positivity) q1 (fun i j => by
      have : d.map (M.e W) - 1 = (d - 1).map (M.e W) := by rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
      rw [this]
      exact (M.nm _ _).1 ((h1 i j).1.trans q) W) fun i j => (M.nm _ _).1 ((h1 i j).2.1.trans (q.trans q1.le)) W
  have r1 : (r : ℂ_[p]) ≠ 0 := by rw [← norm_ne_zero_iff, PadicComplex.norm_extends, norm_ne_zero_iff]; exact sh.1
  have de : (ε • d).map (M.e W) = d.map (M.e W) := by ext i j; simp [(ci.2 W).1 sh.2.1]
  obtain ⟨S, fS, hS⟩ := rc.2.2.2.2.2.1 1 one_pos
  have hg : IsHiggsFieldAt X t ρ V ((r : ℂ_[p])⁻¹ • θ) := hd M n ρ W _ ⟨S, ε • d, η, fS, de ▸ dt, by
      rw [Matrix.map_mul, de, ← e1, sub_sub_cancel, smul_smul, mul_inv_cancel₀ r1, one_smul], fun s hs => ⟨Matrix.ext fun i j => (h1 i j).2.2 s (Fx_antitone Set.subset_union_right hs),
    fun i j => (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (c.κ s).2).trans ((h1 i j).2.1.trans q)), by
      have : (ε • d).map (s • ·) = ε • d.map (s • ·) := by ext i j; simp [smul_mul', ef s (hS _ hs).1]
      rw [this, Matrix.mul_smul, h2 s (hS _ hs).1, Matrix.smul_mul]⟩⟩
  intro i j
  rw [show th X t ρ V = _ from (hu p X hp t B J n ρ rc V hV).unique (Classical.epsilon_spec ⟨_, hg⟩) hg, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, PadicComplex.norm_extends]
  exact mul_le_of_le_one_right (by positivity) (e2 i j)
end ProPGrothendieck.PadicSimpsonCocycles
