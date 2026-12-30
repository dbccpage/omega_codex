import Gln.GaussianModel.FiniteCovers.Rigidity.Frames
import Gln.GaussianModel.FiniteCovers.Cells.BallVolumes
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Asymptotics

noncomputable section
namespace FiniteCoverTheory.Rigid.Ladder
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real Matrix

theorem eventually_sqrt_le (a b : ℝ) {c : ℝ} (p : 0 < c) : ∀ᶠ n : ℕ in atTop, a * (√n + b) ≤ c * n := by
  filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually ((eventually_ge_atTop |b|).and (eventually_ge_atTop (2 * |a| / c)))]
    with n ⟨h, k⟩
  rw [div_le_iff₀ p] at k; dsimp at h k
  calc _ ≤ |a| * |√n + b| := abs_mul a _ ▸ le_abs_self _
    _ ≤ |a| * (√n + √n) := by grw [abs_add_le, h, abs_of_nonneg (sqrt_nonneg _)]
    _ ≤ _ := by nlinarith [mul_self_sqrt n.cast_nonneg, mul_le_mul_of_nonneg_right k (sqrt_nonneg n)]

theorem eventually_le_exp (a : ℝ) (B : ℕ) {c : ℝ} (p : 0 < c) : ∀ᶠ n : ℕ in atTop, a * n ^ B ≤ exp (c * n) := by
  filter_upwards [Moderate.le_exp (f := fun n => a * n ^ B) (by moderate) p, Motives.eventually_far one_pos one_pos] with n h k
  simpa using h _ k

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z) (M : Frame Z)

def HasNull (l : Fin M.D) (A a G ε : ℝ) (z : Z) : Prop := ∃ τ, ‖Pi.single l a - τ‖ ≤ a * ε ∧
  ∀ᵐ ω ∂weights D, |Z.pos (T.θ ω * z⁻¹)| ≤ A → G * ‖(M.val τ (T.θ ω * z⁻¹) : UnitAddCircle)‖ ≤ ε

variable {T M}

theorem exists_null (h : M.Integral T) (l : Fin M.D) {b : ℝ} (two : 2 ≤ b) : ∀ᶠ C : ℕ in atTop, ∀ (A : ℝ) (B : ℕ), ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ S ⊆ unitBand Z √n, MeasurableSet S ∧ ((n : ℝ) ^ K)⁻¹ ≤ volume.real S ∧ ∀ z ∈ S, HasNull T M l A (b ^ n) (exp (n / C)) ((n : ℝ) ^ B)⁻¹ z := by
  obtain ⟨E, g, _, C₁, small⟩ := h l
  obtain ⟨C₂, rep⟩ := exists_represent E
  obtain ⟨Z', _, q, Q, one, big, -, lip⟩ := M.exists_linear
  obtain ⟨k, vol⟩ := Linear.le_volume_colours Z'
  obtain ⟨P, bad⟩ := ((eventually_cofinite.1 small).image fun p : Nat.Primes => log p).bddAbove
  filter_upwards [eventually_cast_ge (8 * C₂), eventually_cast_ge 1] with C eight pC A B
  refine ⟨(B + 1) * k, ?_⟩
  filter_upwards [eventually_cast_ge (2 * Q), eventually_sqrt_le C₁ (1 + A) (c := 2 / C) (by positivity),
    eventually_sqrt_le |M.β| (1 + |Z.pos g|) (c := 8⁻¹) (by simp), eventually_le_exp (2 * Q) B (c := 8⁻¹) (by simp),
    eventually_le_exp 1 B (c := 1 / C) (by positivity), eventually_le_exp 2 0 (c := 2 / C) (by positivity),
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (P + A)] with n nQ h₁ h₂ h₃ h₄ h₅ h₆
  have n2 : (2 : ℝ) ≤ n := by linarith
  let S := q ⁻¹' {z | Z'.pos z ∈ Set.Ico √n (√n + 1) ∧ dist (Z'.phase z) (Z'.phase (q g)⁻¹) < ((n : ℝ) ^ (B + 1))⁻¹}
  have ms : MeasurableSet {z | Z'.pos z ∈ Set.Ico √n (√n + 1) ∧ dist (Z'.phase z) (Z'.phase (q g)⁻¹) < ((n : ℝ) ^ (B + 1))⁻¹} :=
    (band_measurableSet Z' _).inter (Z'.continuous_phase.measurable measurableSet_ball)
  have sub : S ⊆ unitBand Z √n := fun z m => by simpa [unitBand] using m.1
  refine ⟨S, sub, q.measurePreserving.measurable ms, ?_, fun z m => ?_⟩
  · refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top_of_subset sub (by simp))).1 ?_
    rw [q.measurePreserving.measure_preimage ms.nullMeasurableSet]
    refine le_of_eq_of_le (by simp [pow_mul]) (vol _ _ (by positivity) ?_ _ measurableSet_Ico)
    exact inv_anti₀ two_pos (n2.trans (le_self_pow₀ (by linarith) (by simp)))
  obtain ⟨z₁, z₂⟩ := sub m
  obtain ⟨s, near, null⟩ := rep (exp (2 / C * n)) (by simpa using h₅) 0 (b ^ n / exp (M.β * Z.pos (z * g)))
  refine ⟨s • fun i => M.ρ (z * g) i l, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_, ae_weights.2 fun p => ?_⟩
  · have e : (Pi.single l (b ^ n) - s • fun i => M.ρ (z * g) i l : Fin M.D → ℝ) i =
        -(b ^ n * (M.ρ (Z.phase (z * g)) - 1) i l + (s - b ^ n / exp (M.β * Z.pos (z * g))) * M.ρ (z * g) i l) := by
      rw [M.ρ_eq_smul (z * g)]
      simp only [Pi.sub_apply, Pi.single_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply]
      split_ifs <;> field_simp <;> ring
    have d : dist (q (Z.phase (z * g))) 1 ≤ ((n : ℝ) ^ (B + 1))⁻¹ := le_of_eq_of_le (by
      rw [← dist_mul_right (Z'.phase (q z)) _ (Z'.phase (q g)), ← map_mul Z'.phase, ← map_mul Z'.phase, inv_mul_cancel, map_one, Z.phase_apply, Z'.phase_apply]
      simp) m.2.le
    have r : M.β * Z.pos (z * g) ≤ 8⁻¹ * n := (le_abs_self _).trans (le_trans (by
      grw [abs_mul, Z.pos_mul, abs_add_le, abs_of_nonneg ((sqrt_nonneg _).trans z₁), z₂.le, add_assoc]) h₂)
    have x : exp (2 / C * n) ^ C₂ ≤ exp (n / 4) := by
      rw [← exp_nat_mul, exp_le_exp]; field_simp; linarith
    have y : exp (n / 4) * exp (8⁻¹ * n) * exp (8⁻¹ * n) ≤ b ^ n := by
      rw [← exp_add, ← exp_add, ← exp_log (x := b) (by linarith), ← exp_nat_mul, exp_le_exp]
      nlinarith [log_le_log two_pos two, one_sub_inv_le_log_of_pos (x := 2) two_pos]
    rw [e, norm_neg, norm_eq_abs]
    calc _ ≤ b ^ n * (Q * ((n : ℝ) ^ (B + 1))⁻¹) + exp (n / 4) * (Q * exp (8⁻¹ * n)) := by
          grw [abs_add_le, abs_mul, abs_mul, lip _ (by rw [Z.pos_phase]; simp), d, near, x, big, r, abs_of_nonneg (by positivity)]
      _ = (b ^ n * (2 * Q / n) + exp (n / 4) * exp (8⁻¹ * n) * (2 * Q * n ^ B)) / 2 * ((n : ℝ) ^ B)⁻¹ := by field_simp; ring
      _ ≤ _ := by grw [h₃, y, nQ, div_self_le_one]; exact le_of_eq (by ring)
  simp only [T.pos_θ_mul_inv]
  by_cases a : |log p - Z.pos z| ≤ A
  swap; · exact .of_forall fun _ h => (a h).elim
  obtain ⟨a₁, a₂⟩ := abs_le.1 a
  filter_upwards [not_not.1 fun k => (bad ⟨p, k, rfl⟩).not_gt (by dsimp at h₆ ⊢; linarith)] with v sm _
  have e : M.val (s • fun i => M.ρ (z * g) i l) (T.θ (p, v) * z⁻¹) = s * M.row (T.θ (p, v) * g) l := by
    rw [M.val_smul, show T.θ (p, v) * g = T.θ (p, v) * z⁻¹ * (z * g) by group, M.row_mul _ (z * g)]; rfl
  have := null _ (sm.mono (by rw [← exp_log (x := p) (mod_cast p.2.pos), ← exp_nat_mul, exp_le_exp]; exact le_trans (by gcongr; linarith) h₁))
  rw [AddMonoidHom.zero_apply, dist_zero_right] at this
  grw [e, this]; refine le_of_eq_of_le ?_ (inv_anti₀ (by positivity) (one_mul ((n : ℝ) ^ B) ▸ h₄))
  rw [← Real.exp_neg, ← Real.exp_neg, ← exp_add]; congr 1; ring

end FiniteCoverTheory.Rigid.Ladder
