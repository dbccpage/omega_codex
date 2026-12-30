import Gln.GaussianModel.FiniteCovers.Averages.Values.ResponseConcentration

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (PrimePlace placesOver window log_prime_pos)
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.SlidingFunctions.Cells.Value GaussianFoundations.SlidingFunctions.Cells.Build LieCells

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z)

class HasLieCurves : Prop where
  out {Z' : Flow} [Linear Z'] (q : Onto Z Z') : ∃ C, IsCurveOf T.toFrobenius q Neutral C ∧ ∀ p, (∀ u ∈ T.inertia p, q u = 1) → p ∈ C.good

variable {T} in
theorem LieCells.isValue_congr {Y Y' : Z → L.SubspaceFlag} {S B C h δ ε t P₀ P v z z' Λ F} (k : T.IsValue Y' S B C h δ ε t P₀ P v z z' Λ)
    (e : ∀ z, F ≤ Z.pos z → Y' z = Y z) (a : F ≤ Z.pos z + P₀) (b : F ≤ Z.pos z') (c : 0 ≤ P) : T.IsValue Y S B C h δ ε t P₀ P v z z' Λ := by
  have same {z P} (l : F ≤ Z.pos z + P) (R : PrimePlace L → L.SubspaceFlag → Prop) :
      window D 1 P {ω | R ω (Y' (z * T.θ ω))} ≤ window D 1 P {ω | R ω (Y (z * T.θ ω))} :=
    measure_mono_ae <| Marks.ae_window fun p m => .of_forall fun v (r : R _ _) => by rwa [e _ (by simp [T.pos_θ]; linarith [m.1])] at r
  have d : F ≤ Z.pos z' + P := by linarith
  exact ⟨k.1, fun {y r} i w => k.holds i ((same a fun ω x => response ω.2 (D.thick h (Z.pos z - t) ω) y x < r).trans w),
    fun {y γ} i o w => k.fixed i o ((same d fun ω x => δ < rampDist ω.2 (D.thick h (Z.pos z' - t) ω) (γ • x) x).trans w),
    fun i w => e _ b ▸ k.le_rampPairing_of_small_defect i ((same d fun ω x => δ < rampDist ω.2 (D.thick h (Z.pos z' - t) ω) (Y' z') x).trans (e _ b ▸ w))⟩

instance [Averaging L] [HasLieCurves T] : LieThickStripFlagValues T where
  settles B ξ₀ x _ _ q _ p _ e := response_concentration (HasLieCurves.out (T := T) q).choose_spec.1 B ξ₀ x p e
  thick G₀ ξ₀ x := by
    obtain ⟨G, big, BG⟩ := exists_ge_ge 4 (G₀ + 2)
    refine ⟨G, fun ε pε => ?_⟩
    obtain ⟨η, pη, small⟩ := exists_between (show 0 < min G⁻¹ (ε / (10 * G)) by positivity)
    rw [lt_min_iff, lt_inv_comm₀ pη (by positivity), lt_div_iff₀ (by positivity)] at small
    have η₁ : η ≤ 1 := (one_le_inv₀ pη).1 (by linarith)
    refine ⟨η, pη, ?_⟩
    filter_upwards [eventually_cast_ge 10000, eventually_cast_ge (8 * |ξ₀| + 4), eventually_cast_ge (304 / η ^ 2),
      eventually_cast_ge (160 * (|ξ₀| + 1) / η ^ 2)] with B B₁ B₂ B₃ B₄ Z' _ q
    rw [div_le_iff₀ (by positivity)] at B₃ B₄
    have one : (1 : ℝ) ≤ B := by linarith
    have Bη : 304 ≤ B * η := B₃.trans (by gcongr; exact pow_le_of_le_one pη.le η₁ two_ne_zero)
    obtain ⟨C, curve, mem⟩ := HasLieCurves.out (T := T) q
    filter_upwards [curve.exists_steady_background, eventually_sizes (N := B) (b := B ^ 4) (w := B ^ 15) (ε := ((B : ℝ) ^ 28)⁻¹) (by linarith) (abs_nonneg ξ₀)
      (by grw [B₂]; linarith) (by push_cast; field_simp; linarith [le_self_pow₀ (n := 11) one (by simp)])
      ⟨by positivity, by grw [← le_self_pow₀ one (by simp), ← B₁]; norm_num⟩, eventually_cast_ge (2 * (η * B ^ 36)), eventually_cast_ge (exp (-min x (-2))),
      eventually_log_ge 2000, eventually_log_ge (-2 * x), eventually_cast_ge (B ^ 2)]
      with j probes sizes jh je jK jx jB m marking steady t norm S cS p good
    obtain ⟨κ, all⟩ := probes (x := 1) (y := 0) (η := η * (η / 20)) sizes (marking_mono marking le_rfl (le_abs_self _)) marking.neutral steady (by simp)
      (by grw [exp_neg, ← le_sqrt_of_sq_le jB, ← show (B : ℝ) ≤ exp B by linarith [add_one_le_exp (B : ℝ)]]; field_simp; linarith) cS
    obtain ⟨A, M, ⟨eb, ew, eε, eR, -⟩, ⟨g, eC⟩, -⟩ := all t
    clear probes all
    filter_upwards [A.ae_at (p := p) (eC ▸ mem p good)] with v o k far P₀ f₀ P f
    have h₁ : 1 ≤ η * B ^ 36 := by grw [← le_self_pow₀ one (by simp)]; linarith
    have jR : j ≤ A.R := eR ▸ le_self_pow₀ (by linarith) (by simp)
    have lowest {P} (f : log j ^ 2 ≤ P) : A.Allows (η * B ^ 36) (min x (-2)) P := ⟨⟨by linarith [A.inv_le, A.small], by linarith⟩,
      inv_le_of_inv_le₀ (exp_pos _) (by rw [← exp_neg]; linarith), by
        rw [← log_le_iff_le_exp (pow_pos A.R_pos _), eR, log_pow, log_pow]; push_cast; nlinarith only [f, jK]⟩
    have allows {P} (f : log j ^ 2 ≤ P) := (lowest f).mono (min_le_left ..)
    have near := M.nearly marking.marked pη le_rfl
    have moved {P} (f : log j ^ 2 ≤ P) (ξ) := Nearly.translates (μ := window D 1 P) (ξ := ξ) (c := 0.1) (η := η) (fun p : Nat.Primes => log p) T.measurable_θ
      measurable_fst T.pos_θ (.of_forall fun _ => near _) (by norm_num) (by grw [A.window_le (allows f).far']; linarith)
    have c := (common (b := B ^ 4) (n := B ^ 9) (κ := ((B : ℝ) ^ 10)⁻¹) M.levels o eb.le (by simpa using one_le_pow₀ one) ⟨pη.le, η₁⟩
      (by push_cast; field_simp; linarith) (by rw [eε]; push_cast; field_simp; linarith) (by rw [eε]; gcongr; norm_num) (by push_cast; field_simp; linarith)
      (by rw [eb, ew]; push_cast; field_simp; linarith) (by rw [ew]; push_cast; field_simp; linarith) (allows f₀) (allows f) k).onto q
    have all := (((c.le (η := η) (by push_cast; field_simp; linarith)).and (moved f₀ _)).and (.mul (T.θ (p, v) ^ k) ((moved f _).and (near _)))).le (η := ε)
      (by nlinarith only [small.2, big, pη])
    rw [Nearly.iff_le pε.le, Measure.restrict_apply' (band_measurableSet ..)] at all
    refine all.trans' (measure_mono fun z bad => ⟨fun ⟨⟨⟨Λ, c⟩, low⟩, high, here⟩ => bad.2 ⟨Λ, ?_⟩, bad.1⟩)
    rw [M.frob, ← map_pow, ← map_mul] at c
    let Y (z : Z) := if log j ^ 2 / 2 ≤ Z.pos z then T.avg m t z else 0
    have same (z) (l : log j ^ 2 / 2 ≤ Z.pos z) : Y z = T.avg m t z := ite_eq_left l
    have up {P} (f : log j ^ 2 ≤ P) : log j ^ 2 / 2 ≤ Z.pos z + P := by nlinarith only [bad.1.1, f, jx, jK]
    have up' : log j ^ 2 / 2 ≤ Z.pos (z * T.θ (p, v) ^ k) := by simpa [T.pos_θ] using up far
    have pP : 0 ≤ P := (sq_nonneg _).trans f
    have change {z P} (l : log j ^ 2 / 2 ≤ Z.pos z + P) (n : Nearly (window D 1 P) 0.1 fun ω => d2 (A.Y (q (z * T.θ ω))) (T.avg m t (z * T.θ ω)) ≤ η) :
        Nearly (window D 1 P) 0.1 fun ω => d2 (A.Y (q (z * T.θ ω))) (Y (z * T.θ ω)) ≤ η :=
      n.mono_ae le_rfl <| Marks.ae_window fun p m => .of_forall fun v r => by rwa [same _ (by simp [T.pos_θ]; linarith only [m.1, l])]
    refine isValue_congr ?_ same (up f₀) up' pP
    simpa only [M.t_eq, mul_div_cancel_left₀ _ pη.ne'] using c.isValue (Y := Y) (B := G₀) M.frob M.subset ((lowest f₀).mono (by simp))
      ((lowest f).mono (by simp)) pη big (by linarith)
      small.1.le (max_le eb.le (by grw [show η⁻¹ ≤ B by field_simp; linarith]; exact pow_le_pow_right₀ one (by simp))) le_rfl
      (fun z => by simp only [Y]; split_ifs with l; exacts [by linarith [norm z l], by simp; linarith]) (by rwa [same _ up']) (change (up f₀) low)
      (change (by linarith) high) (ε := ε) (by linarith)

end FiniteCoverTheory
