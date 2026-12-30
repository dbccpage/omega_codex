import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Cells.BackgroundPartitions
import Gln.GaussianModel.FiniteCovers.Averages.Values.Congruences

noncomputable section
namespace FiniteCoverTheory.Converse.Tiled
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (window log_prime_pos)
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.SlidingFunctions.Cells.Crossing LieCells

variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Frobenius D Z) (Q : Class L)

theorem crossing_pow (a : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ {Y : Flow} {q : Onto Z Y} {C m}, Carries T Q q j C m → ∀ t, ∀ h ∈ Icc ((j : ℝ) ^ a)⁻¹ (j ^ a), ∀ d,
    ∀ ξ ≥ log j ^ 2, (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D (T.avg m t) T.θ (window D 1 P) h t ξ' ≤ d) → ∀ p ∈ C.good, ∀ k : ℕ,
      defect D (T.avg m t) (T.θ · ^ k) (onPrime D p) (h / 4) t ξ ≤ 16 / 3 * d + ((j : ℝ) ^ a)⁻¹ := by
  obtain ⟨b, models⟩ := models T Q (a + 1)
  obtain ⟨K, one⟩ := models (b + 1) (by omega) ((b + a + 1) * 3) (by omega)
  obtain ⟨K', two⟩ := models (K * 6 + (b + a + 1)) (by omega) (K * 6 + (b + a + 1) * 3) (by omega)
  filter_upwards [one, two, eventually_pow_le (K * 20), eventually_pow_le (K' * 20), eventually_cast_ge 200]
    with j one two f f' big Y q C m fine t h mem d ξ far hyp p good k
  have j₁ : (1 : ℝ) ≤ j := by linarith
  have ph : 0 < h := lt_of_lt_of_le (by positivity) mem.1
  have := log_prime_pos p
  obtain ⟨A, M, eb, small, far, g, c⟩ : ∃ A, Modelled T m t ((j : ℝ) ^ (a + 1))⁻¹ ∅ q A ∧ A.b = j ^ b ∧
      A.ε ≤ (((j : ℝ) ^ (b + a + 1)) ^ 3)⁻¹ ∧ A.R ^ 20 ≤ exp ξ ∧ p ∈ A.C.good ∧
      (A.R ^ 6 ≤ log p ∨ log p * A.ε ≤ (((j : ℝ) ^ (b + a + 1)) ^ 3)⁻¹ ∧ 2 * h * log p + 4 * A.b ≤ A.w) := by
    obtain l | l := le_total ((j : ℝ) ^ (K * 6)) (log p)
    · obtain ⟨A, M, eb, -, e, R, g⟩ := one fine t
      exact ⟨A, M, eb, by rw [e, pow_mul], by rw [R, ← pow_mul]; exact f ξ far, g p good, .inl (by rwa [R, ← pow_mul])⟩
    obtain ⟨A, M, eb, w, e, R, g⟩ := two fine t
    refine ⟨A, M, eb, by rw [e, ← pow_mul]; gcongr; omega, by rw [R, ← pow_mul]; exact f' ξ far, g p good, .inr ⟨?_, ?_⟩⟩
    · grw [e, l, ← pow_mul, pow_add _ (K * 6)]; field_simp; rfl
    have le {i} (k : i ≤ K * 6 + (b + a)) : 200 * (j : ℝ) ^ i ≤ j ^ (K * 6 + (b + a + 1)) := by grw [big, ← pow_succ']; exact pow_le_pow_right₀ j₁ (by omega)
    grw [eb, w, l, mem.2, mul_assoc, ← pow_add, Nat.cast_pow]
    linarith [le (i := b) (by omega), le (i := a + K * 6) (by omega), one_le_pow₀ (n := b) j₁]
  have le : (j : ℝ) ^ a ≤ j ^ (b + a + 1) := pow_le_pow_right₀ j₁ (by omega)
  have key := LieCells.stage_crossing (n := j ^ (b + a + 1)) (h := h) (d := d + 8 * ((j : ℝ) ^ (a + 1))⁻¹) M.levels
    (by push_cast; linarith [le_self_pow₀ j₁ (b + a).add_one_ne_zero]) (by rwa [Nat.cast_pow])
    (by push_cast; exact ⟨le_trans (by grw [le]) mem.1, mem.2.trans le⟩) far g (by rwa [Nat.cast_pow])
    (fun ξ' l => (hyp ξ' l).mono fun P k => by linarith [(abs_le.1 (M.defect_window fine.marked ph (by positivity) ξ' P)).1]) k
  grw [sub_le_iff_le_add.1 (le_of_abs_le (M.defect_pow fine.marked (ae_onPrime p) (div_pos ph four_pos) k ξ)), key, eb, probReal_univ]
  simp only [Nat.cast_pow]; simp only [pow_add]; field_simp; linarith

theorem thin (a : ℕ) : ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {Y : Flow} {q : Onto Z Y} {C m}, Carries T Q q j C m → ∀ t, ∀ ξ ≥ log j ^ 2, ∀ p ∈ C.good, ∀ k : ℕ,
    defect D (T.avg m t) (T.θ · ^ k) (onPrime D p) ((j : ℝ) ^ K)⁻¹ t ξ ≤ ((j : ℝ) ^ a)⁻¹ := by
  obtain ⟨b, models⟩ := models T Q (a + 1)
  obtain ⟨K, one⟩ := models (b + 1) (by omega) ((b + (a + 1)) * 2) (by omega)
  use K + 1
  filter_upwards [one, crossing_pow T Q (K + (a + 1)), eventually_pow_le (K * 20), eventually_cast_ge 1000] with j one c f big Y q C m fine t ξ far p good k
  have j₁ : (1 : ℝ) ≤ j := by linarith
  have marked := fine.marked
  obtain ⟨S, M, eb, -, e, R, -⟩ := one fine t
  obtain ⟨G⟩ := Crossing.exists_grid (n := j ^ (b + (a + 1))) M.levels (by push_cast; exact le_trans (by linarith) (le_self_pow₀ j₁ (by omega)))
    (by rw [e, pow_mul, Nat.cast_pow])
  replace c := c fine t ((j : ℝ) ^ K)⁻¹ ⟨by gcongr; omega, (inv_le_one_of_one_le₀ (one_le_pow₀ j₁)).trans (one_le_pow₀ j₁)⟩ (108 / j ^ (a + 1)) ξ far
    (fun ξ' l => (tendsto_exp_atTop.eventually_ge_atTop (S.R ^ 20)).frequently.mono fun P k => by
      grw [← R, sub_le_iff_le_add.1 (le_of_abs_le (M.defect_window marked (inv_pos.2 S.R_pos) (by positivity) ξ' P)),
        G.thin (by rw [R, ← pow_mul]; exact f ξ' (le_trans far l)) k, eb, Nat.cast_pow, pow_add _ b]
      field_simp; norm_num) p good k
  refine le_trans ?_ (c.trans (by grw [← pow_le_pow_right₀ j₁ (Nat.le_add_left (a + 1) K)]; simp only [pow_succ]; field_simp; linarith))
  exact integral_mono (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)) fun z =>
    integral_mono_ae (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)) <| (ae_onPrime p).mono fun ω o =>
      monotone_flagDist _ _ _ (Marks.thick_le o (by positivity) (by rw [pow_succ]; field_simp; linarith) le_rfl)

end FiniteCoverTheory.Converse.Tiled
