import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentStabilizer.LieAlgebraAction
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.StabiliserUnipotent

theorem le_one_of_poly (a K : ℝ) (P : ℕ) (ha0 : 0 ≤ a) (h : ∀ n : ℕ, a ^ n ≤ K * ((n : ℝ) + 1) ^ P) : a ≤ 1 := by
  by_contra ha
  push Not at ha
  have K0 : 1 ≤ K := by simpa using h 0
  have t := tendsto_pow_const_div_const_pow_of_one_lt P ha
  have ev := (t.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (K * 2 ^ P) by positivity))).and (eventually_ge_atTop 1)
  obtain ⟨n, h1, h2⟩ := ev.exists
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h2
  have e1 : ((n : ℝ) + 1) ^ P ≤ 2 ^ P * (n : ℝ) ^ P := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) P
  have e2 : a ^ n ≤ K * 2 ^ P * (n : ℝ) ^ P := by
    calc a ^ n ≤ K * ((n : ℝ) + 1) ^ P := h n
      _ ≤ K * (2 ^ P * (n : ℝ) ^ P) := by gcongr
      _ = _ := by ring
  have apos : 0 < a ^ n := by positivity
  rw [div_lt_div_iff₀ apos (by positivity), one_mul] at h1
  linarith

section meas
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

theorem fac_eq (φ : G ≃ₜ+ G) : ∃ a : ℝ≥0, μ.map φ = a • μ := by
  have := φ.isAddHaarMeasure_map μ
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul (μ.map φ) μ⟩

theorem iter_map (φ : G ≃ₜ+ G) (a : ℝ≥0) (h : μ.map φ = a • μ) (n : ℕ) : μ.map (φ^[n]) = a ^ n • μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hφ : Measurable (φ : G → G) := (map_continuous φ).measurable
    rw [Function.iterate_succ', ← Measure.map_map hφ (hφ.iterate n), ih, Measure.map_smul, h, smul_smul, pow_succ]
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim | (apply MeasureTheory.MemLp.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim))

theorem le_one_of_growth (φ ψ : G ≃ₜ+ G) (a b : ℝ≥0) (ha : μ.map φ = a • μ) (hb : μ.map ψ = b • μ)
    (W : Set G) (hWc : IsCompact W) (hWo : (interior W).Nonempty) (C : ℝ) (p : ℕ)
    (hgrow : ∀ n m : ℕ, C * ((n : ℝ) + 1) ^ p ≤ 2 ^ m → (φ^[n]) ⁻¹' W ⊆ (ψ^[m]) ⁻¹' W) : a ≤ 1 := by
  have hW0 : μ W ≠ 0 := ((isOpen_interior.measure_pos μ hWo).trans_le (measure_mono interior_subset)).ne'
  have hW1 : μ W ≠ ⊤ := hWc.measure_lt_top.ne
  have hWm : MeasurableSet W := hWc.measurableSet
  have key : ∀ n m : ℕ, C * ((n : ℝ) + 1) ^ p ≤ 2 ^ m → a ^ n ≤ b ^ m := fun n m hm => by
    have e1 := congrArg (fun ν : Measure G => ν W) (iter_map μ φ a ha n)
    have e2 := congrArg (fun ν : Measure G => ν W) (iter_map μ ψ b hb m)
    have hφ : Measurable (φ : G → G) := (map_continuous φ).measurable
    have hψ : Measurable (ψ : G → G) := (map_continuous ψ).measurable
    simp only [Measure.map_apply (hφ.iterate n) hWm,
      Measure.map_apply (hψ.iterate m) hWm, Measure.smul_apply, ENNReal.smul_def,
      smul_eq_mul] at e1 e2
    have := (measure_mono (μ := μ) (hgrow n m hm))
    rw [e1, e2] at this
    have := (ENNReal.mul_le_mul_iff_left hW0 hW1).1 this
    exact_mod_cast this
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (b : ℝ) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine le_one_of_poly a (2 ^ (q * m₀) * 2 ^ (p * q)) (p * q) a.2 fun n => ?_
  set j := Nat.log 2 (n + 1)
  have hj1 : n + 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hj2 : 2 ^ j ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hm : C * ((n : ℝ) + 1) ^ p ≤ 2 ^ (m₀ + p * (j + 1)) := by
    have : ((n : ℝ) + 1) ^ p ≤ ((2 : ℝ) ^ (j + 1)) ^ p := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hj1.le) p
    calc C * ((n : ℝ) + 1) ^ p ≤ 2 ^ m₀ * ((n : ℝ) + 1) ^ p := by gcongr
      _ ≤ 2 ^ m₀ * ((2 : ℝ) ^ (j + 1)) ^ p := by gcongr
      _ = _ := by rw [← pow_mul, pow_add, mul_comm (j + 1) p]
  have k1 := key n _ hm
  have bb : (b : ℝ) ≤ 2 ^ q := hq.le
  have k2 : ((a : ℝ)) ^ n ≤ (b : ℝ) ^ (m₀ + p * (j + 1)) := by exact_mod_cast k1
  calc (a : ℝ) ^ n ≤ (b : ℝ) ^ (m₀ + p * (j + 1)) := k2
    _ ≤ ((2 : ℝ) ^ q) ^ (m₀ + p * (j + 1)) := pow_le_pow_left₀ b.2 bb _
    _ = 2 ^ (q * m₀) * ((2 : ℝ) ^ (j + 1)) ^ (p * q) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (q * m₀) * (2 * ((n : ℝ) + 1)) ^ (p * q) := by
        gcongr
        rw [pow_succ, mul_comm]
        gcongr
        exact_mod_cast hj2
    _ = _ := by rw [mul_pow]; ring
end meas
end ArtinGaloisProofs.StabiliserUnipotent
