import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Boundary

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open _root_.FormsAsCovers.Summit.Boundary
open Grand Grand.Limit Real Set NumberField FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders
open scoped ContDiff SchwartzMap
open FormsAsCovers.Infinity FormsAsCovers.Infinity.Pole

attribute [local instance] HasField.neZero

variable {n : ℕ} {P : Type} [Divisors P] {ψ : ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] {c : P → Chain n} (two : n = 2)
  (k : IsChains c) (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ) (nn : 0 ≤ ψ)
include two k smooth compact nn

theorem exists_flats {N d M₁ V} (N0 : N ≠ 0) (d0 : d ≠ 0) (h : FormsAsCovers.Infinity.True.Base.IsStrict c ψ N d M₁ V) (legs : ∀ p, 0 < V p → IsFinite (c p) ∨ IsQuaternion (c p)) (o : ℕ) :
    ∃ M, Exact.IsBase o c 0 M ∧ 0 ≤ M ∧ ∃ S : Set (Exponent n),
      (S.Countable ∧ ∃ K : ℝ, ∀ φ ∈ S, ∀ p, IsFinite (c p) ∨ IsQuaternion (c p) → (c p).val φ ≤ V p + K * ((c p).z + (c p).mirror.z)) ∧
      Approach ((fun φ p => (c p).val φ) '' S) V (fun p => (c p).z + (c p).mirror.z) M := by
  obtain ⟨Q, _, O, ρ, c', _, -, k', -, same, off, base⟩ := Exact.exists_base k (zero_mem _) o
  obtain ⟨H, A, ⟨_, fills⟩, order⟩ := exists_fills two k' smooth compact nn
  obtain ⟨B, B0, pole⟩ := h.pole
  obtain ⟨K, large⟩ := exists_nat_ge (|A| + |M₁| + B + (log N + log d))
  obtain ⟨ν, bad⟩ : ∃ ν, ∀ c : Chain n, c.val ν = c.zp N + c.zp d - c.z * (log N + log d) := by
    choose ν eq using fun k : ℕ => show ∃ ν, ∀ c : Chain n, c.val ν = c.anomaly k from FormsAsCovers.Blur.Periods.exists_val _
    exact ⟨ν N + ν d, fun c => by rw [map_add, eq, eq, c.anomaly_nat N0, c.anomaly_nat d0]; ring⟩
  choose s below near using fun j : ℕ => fills (1 / (j + 1)) (by positivity)
  have pos : 0 ≤ True.pull O ρ (majorant (P := Q)) := indicator_nonneg fun _ _ => (Divisors.majorant_pos _).le
  have close (p) (legs : IsFinite (c p) ∨ IsQuaternion (c p)) : |H (ρ p) - (c p).val ν - 4 * V p| ≤ K * ((c p).z + (c p).mirror.z) := by
    have z := (c p).z_nonneg; have z' := (c p).mirror.z_nonneg
    replace order := (same p).1 ▸ order (ρ p)
    grw [← large, bad]
    obtain f | q := legs
    · simp [(order.1 f).unique (h.hasSum f), f.1, f.2]
    have a := abs_le.1 ((order.mono (le_abs_self A)).2 q)
    have b := abs_le.1 (show |M₁ * (c p).z| ≤ |M₁| * ((c p).z + (c p).mirror.z) by rw [abs_mul, abs_of_nonneg z]; gcongr; linarith only [z'])
    have w : 0 ≤ log N + log d := by positivity
    simp only [(c p).zp_eq_zero_of_z_pos q.2.choose_spec.z_pos]
    exact abs_le.2 ⟨by linarith only [a.1, b.1, (pole p q).1, mul_nonneg w z, mul_nonneg w z', mul_nonneg B0 (add_nonneg z z')], by linarith only [a.2, b.2, (pole p q).2, mul_nonneg w z']⟩
  refine ⟨_, base _ Divisors.majorant_mem, pos, ⋃ j, (fun φ => (4⁻¹ : ℝ) • (φ - ν)) '' (s j : Set (Exponent n)),
    ⟨countable_iUnion fun j => (s j).countable_toSet.image _, K / 4, fun _ m p legs => ?_⟩, fun ε ε0 => ?_⟩
  · obtain ⟨j, φ, i, rfl⟩ := mem_iUnion.1 m
    have := (same p).1 ▸ (below j φ i).2 (ρ p) trivial
    rw [show (c p).val ((4⁻¹ : ℝ) • (φ - ν)) = 4⁻¹ * ((c p).val φ - (c p).val ν) by simp]; linarith only [this, le_of_abs_le (close p legs)]
  obtain ⟨j, small⟩ := exists_nat_one_div_lt ε0
  refine ⟨K, _, image_mono (subset_iUnion _ j), ((s j).finite_toSet.image _).image _, fun p l => ?_⟩
  replace close := close p (legs p l)
  have W0 := (abs_nonneg _).trans close
  have linear (φ : Exponent n) : (c p).val ((4⁻¹ : ℝ) • (φ - ν)) = 4⁻¹ * ((c p).val φ - (c p).val ν) := by simp
  simp only [forall_mem_image, exists_mem_image, linear]
  refine ⟨fun φ m => by linarith only [(same p).1 ▸ (below j φ m).2 (ρ p) trivial, (abs_le.1 close).2, W0], ?_⟩
  obtain ⟨φ, m, le⟩ := near j (ρ p) trivial
  have : H (ρ p) ≤ (c p).val φ + ε * True.pull O ρ majorant p := by
    have := Divisors.majorant_pos (ρ p)
    by_cases o : p ∈ O
    · grw [le, (same p).1, small, True.pull, indicator_of_mem o]; rfl
    have zero (φ) : (c p).val φ = 0 := (off p o).2 _
    rw [zero, zero_add]
    refine le_trans (ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (majorant (ρ p))) fun j => ?_) ((zero_mul _).trans_le (mul_nonneg ε0.le (pos p)))
    obtain ⟨φ, -, le⟩ := near j (ρ p) trivial
    rwa [(same p).1, zero, zero_add] at le
  exact ⟨φ, m, by linarith only [this, (abs_le.1 close).1, W0, mul_nonneg ε0.le (pos p)]⟩

end FormsAsCovers.Summit.Far.Long
