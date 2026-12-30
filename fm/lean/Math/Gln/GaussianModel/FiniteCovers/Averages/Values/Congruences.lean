import Gln.GaussianModel.FiniteCovers.Averages.Values.BackgroundExistence
import Gln.GaussianModel.FiniteCovers.Averages.Values.ArbitraryCells
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Crossing.Main

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (PrimePlace placesOver window log_prime_pos)
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.SlidingFunctions.Cells.Crossing
open LieCells

variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Frobenius D Z} {m : Z → L.SubspaceFlag}

namespace LieCells
variable {h t η : ℝ} {μ : Measure (PrimePlace L)} [IsFiniteMeasure μ]

theorem Modelled.defect_pow {S} {q : Onto Z Z'} {A} (M : Modelled T m t η S q A) (b : Marked m) (o : ∀ᵐ ω ∂μ, LiesOver D ω.1 ω.2) (p : 0 < h) (k : ℕ) (ξ) :
    |defect D (T.avg m t) (T.θ · ^ k) μ h t ξ - defect D A.Y (A.C.frob · ^ k) μ h A.t ξ| ≤ μ.real univ * (2 * η) := by
  have y := A.bddFlags_Y.comp q.measurePreserving.measurable; have := A.C.measurable_frob
  have y' : BddFlags fun z => T.avg m t z := by fun_prop
  have e : defect D A.Y (A.C.frob · ^ k) μ h A.t ξ = defect D (fun z => A.Y (q z)) (T.θ · ^ k) μ h t ξ := by
    rw [defect, ← onBand, ← (preserving_onto q ξ).map_eq, integral_map (preserving_onto q ξ).aemeasurable (BddReal.measurable (by fun_prop)).aestronglyMeasurable]
    simp [defect, M.frob, M.t_eq, q.pos_hom]
  rw [e, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨defect_le y' y (by fun_prop) o p (by simpa only [d2_comm] using M.near) .., defect_le y y' (by fun_prop) o p M.near ..⟩

theorem Modelled.defect_window {S} {q : Onto Z Z'} {A} (M : Modelled T m t η S q A) (b : Marked m) (p : 0 < h) (n : 0 ≤ η) (ξ P) :
    |defect D (T.avg m t) T.θ (window D 1 P) h t ξ - defect D A.Y A.C.frob (window D 1 P) h A.t ξ| ≤ 8 * η := by
  have := M.defect_pow (μ := window D 1 P) b Marks.ae_lies p 1 ξ
  simp only [pow_one] at this; grw [window_le] at this; linarith

end LieCells

namespace IsCurveOf
variable [Linear Z'] {q : Onto Z Z'} {Q : Class L} {C : FullCurve D Z'} (curve : IsCurveOf T q Q C)
include curve

theorem crossing_pow (a : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ m, FineIn Q q j m → ∀ t, ∀ h ∈ Icc ((j : ℝ) ^ a)⁻¹ (j ^ a), ∀ d, ∀ ξ ≥ log j ^ 2,
    (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D (T.avg m t) T.θ (window D 1 P) h t ξ' ≤ d) → ∀ p ∈ C.good, ∀ k : ℕ,
      defect D (T.avg m t) (T.θ · ^ k) (onPrime D p) (h / 4) t ξ ≤ 16 / 3 * d + ((j : ℝ) ^ a)⁻¹ := by
  obtain ⟨b, models⟩ := curve.models (a + 1)
  obtain ⟨K, one⟩ := models (b + 1) (by omega) ((b + a + 1) * 3) (by omega)
  obtain ⟨K', two⟩ := models (K * 6 + (b + a + 1)) (by omega) (K * 6 + (b + a + 1) * 3) (by omega)
  filter_upwards [one, two, eventually_pow_le (K * 20), eventually_pow_le (K' * 20), eventually_cast_ge 200] with j one two f f' big m fine t h mem d ξ far hyp p good k
  have j₁ : (1 : ℝ) ≤ j := by linarith
  have ph : 0 < h := lt_of_lt_of_le (by positivity) mem.1
  have := log_prime_pos p
  obtain ⟨A, M, eb, small, far, g, c⟩ : ∃ A, Modelled T m t ((j : ℝ) ^ (a + 1))⁻¹ ∅ q A ∧ A.b = j ^ b ∧
      A.ε ≤ (((j : ℝ) ^ (b + a + 1)) ^ 3)⁻¹ ∧ A.R ^ 20 ≤ exp ξ ∧ p ∈ A.C.good ∧
      (A.R ^ 6 ≤ log p ∨ log p * A.ε ≤ (((j : ℝ) ^ (b + a + 1)) ^ 3)⁻¹ ∧ 2 * h * log p + 4 * A.b ≤ A.w) := by
    obtain l | l := le_total ((j : ℝ) ^ (K * 6)) (log p)
    · obtain ⟨A, M, eb, -, e, R, g⟩ := one m fine t ∅ countable_empty
      exact ⟨A, M, eb, by rw [e, pow_mul], by rw [R, ← pow_mul]; exact f ξ far, g p good, .inl (by rwa [R, ← pow_mul])⟩
    obtain ⟨A, M, eb, w, e, R, g⟩ := two m fine t ∅ countable_empty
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

theorem crossing : ∀ᶠ j : ℕ in atTop, ∀ m, FineIn Q q j m → ∀ t, ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∀ ε ≥ (j : ℝ)⁻¹, ∀ ξ ≥ log j ^ 2,
    (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, ∫ z in unitBand Z ξ',
      ∫ ω, flagDist ω.2 (D.thick (4 * h) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε) →
    ∀ p ∈ C.good, ∀ k : ℕ, ∫ z in unitBand Z ξ,
      ∫ v, flagDist v (D.thick h (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ 100 * ε := by
  filter_upwards [curve.crossing_pow 2, eventually_cast_ge 4] with j c big m fine t h mem ε l ξ far hyp p good k
  have pj : 0 < (j : ℝ)⁻¹ := by positivity
  have le : ((j : ℝ) ^ 2)⁻¹ ≤ (j : ℝ)⁻¹ := by gcongr; nlinarith
  have := c m fine t (4 * h) ⟨by linarith [mem.1], by nlinarith [mem.2]⟩ ε ξ far hyp p good k
  simp only [defect, integral_onPrime, mul_div_cancel_left₀ h four_ne_zero] at this; linarith

theorem thin (A : ℕ) : ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ m, FineIn Q q j m → ∀ t, ∀ ξ ≥ log j ^ 2, ∀ p ∈ C.good, ∀ k : ℕ,
    ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick ((j : ℝ) ^ K)⁻¹ (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤
      ((j : ℝ) ^ A)⁻¹ := by
  obtain ⟨b, models⟩ := curve.models (A * 3 + 13)
  obtain ⟨K, one⟩ := models (b + 1) (by omega) ((b + (A * 3 + 13)) * 2) (by omega)
  use K + A + 11
  filter_upwards [one, curve.crossing_pow (K + (A * 3 + 13)), eventually_pow_le (K * 20), eventually_cast_ge 1000] with j one c f big m fine t ξ far p good k
  have j₁ : (1 : ℝ) ≤ j := by linarith
  have marked := fine.marked
  obtain ⟨S, M, eb, -, e, R, -⟩ := one m fine t ∅ countable_empty
  obtain ⟨G⟩ := Crossing.exists_grid (n := j ^ (b + (A * 3 + 13))) M.levels (by push_cast; exact le_trans (by linarith) (le_self_pow₀ j₁ (by omega)))
    (by rw [e, pow_mul, Nat.cast_pow])
  replace c := c m fine t ((j : ℝ) ^ K)⁻¹ ⟨by gcongr; omega, (inv_le_one_of_one_le₀ (one_le_pow₀ j₁)).trans (one_le_pow₀ j₁)⟩ (108 / j ^ (A * 3 + 13)) ξ far
    (fun ξ' l => (tendsto_exp_atTop.eventually_ge_atTop (S.R ^ 20)).frequently.mono fun P k => by
      grw [← R, sub_le_iff_le_add.1 (le_of_abs_le (M.defect_window marked (inv_pos.2 S.R_pos) (by positivity) ξ' P)),
        G.thin (by rw [R, ← pow_mul]; exact f ξ' (le_trans far l)) k, eb, Nat.cast_pow, pow_add _ b]
      field_simp; norm_num) p good k
  have r := ramps_le (Y := fun z => T.avg m t z) (θ := (T.θ · ^ k)) (B := j ^ 9) (s := ((j : ℝ) ^ (A + 1))⁻¹) (h' := ((j : ℝ) ^ (K + A + 11))⁻¹)
    (h := ((j : ℝ) ^ K)⁻¹ / 4) (by fun_prop) (by fun_prop) (ae_onPrime (D := D) p) (one_le_pow₀ j₁)
    (fun z => le_trans (T.momentLE_avg fine.toIsMarking t z) (ENNReal.ofReal_le_ofReal (by
      grw [show 8 * log j + 4 ≤ (j : ℝ) ^ 2 by nlinarith only [big, log_le_self j.cast_nonneg]]; linarith))) (by positivity) (by positivity)
    (by simp only [pow_add]; field_simp; linarith) t ξ
  simp only [integral_onPrime] at r
  grw [r, c, probReal_univ, ← pow_le_pow_right₀ j₁ (Nat.le_add_left (A * 3 + 13) K)]; simp only [pow_add, pow_mul]; field_simp; nlinarith only [big]

end IsCurveOf
end FiniteCoverTheory
