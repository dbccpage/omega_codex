import Mathlib

open Filter MeasureTheory Set SchwartzMap Topology Metric
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixFourierSchwartzContinuity

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def eb : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
def et (x : V) : ℝ := (eb : ContDiffBump (0 : V)) x

lemma contDiff_cutoff₃ : ContDiff ℝ ∞ (et : V → ℝ) := (eb (V := V)).contDiff

lemma et_bd (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : V, ‖iteratedFDeriv ℝ i (et : V → ℝ) y‖ ≤ B := by
  have h1 : Continuous (iteratedFDeriv ℝ i (et : V → ℝ)) :=
    (contDiff_cutoff₃.of_le (mod_cast le_top)).continuous_iteratedFDeriv'
  have h2 : HasCompactSupport (iteratedFDeriv ℝ i (et : V → ℝ)) :=
    (eb (V := V)).hasCompactSupport.iteratedFDeriv i
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support h2
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

def es (m : ℕ) (x : V) : ℝ := et (((m : ℝ) + 1)⁻¹ • x)

lemma contDiff_scaledCutoff (m : ℕ) : ContDiff ℝ ∞ (es m : V → ℝ) :=
  contDiff_cutoff₃.comp (contDiff_const_smul _)

lemma exists_bound_iteratedFDeriv_scaledCutoff (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ) (y : V), ‖iteratedFDeriv ℝ i (es m : V → ℝ) y‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := et_bd (V := V) i
  refine ⟨B, hB, fun m y => ?_⟩
  have e := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := i) (f := (et : V → ℝ)) ((m : ℝ) + 1)⁻¹
    (contDiff_cutoff₃.of_le (mod_cast le_top))
  have e' : iteratedFDeriv ℝ i (es m : V → ℝ) y =
      (((m : ℝ) + 1)⁻¹) ^ i • iteratedFDeriv ℝ i (et : V → ℝ) (((m : ℝ) + 1)⁻¹ • y) := congrFun e y
  rw [e', norm_smul]
  have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : ‖(((m : ℝ) + 1)⁻¹) ^ i‖ ≤ 1 := by
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  calc _ ≤ 1 * B := mul_le_mul h1 (h _) (norm_nonneg _) zero_le_one
    _ = B := one_mul _

lemma scaledCutoff_eq_one (m : ℕ) {x : V} (hx : ‖x‖ < (m : ℝ) + 1) : es m x = 1 := by
  refine (eb (V := V)).one_of_mem_closedBall (x := ((m : ℝ) + 1)⁻¹ • x) ?_
  have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  show _ ≤ (1 : ℝ)
  rw [inv_mul_le_iff₀ h0]; linarith

lemma hasCompactSupport_es (m : ℕ) : HasCompactSupport (es m : V → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (2 * ((m : ℝ) + 1)))
  intro x hx
  have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have : ((m : ℝ) + 1)⁻¹ • x ∈ Function.support (eb : ContDiffBump (0 : V)) := hx
  rw [(eb (V := V)).support_eq, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at this
  have h2 : ((m : ℝ) + 1)⁻¹ * ‖x‖ < 2 := this
  rw [inv_mul_lt_iff₀ h0] at h2
  rw [mem_closedBall, dist_zero_right]; linarith

def SchwartzCutoff (Ψ : 𝓢(V, ℂ)) (m : ℕ) : 𝓢(V, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => es m x • Ψ x) (hasCompactSupport_es m).smul_right
    ((contDiff_scaledCutoff m).smul (Ψ.smooth ⊤))

lemma Th_apply (Ψ : 𝓢(V, ℂ)) (m : ℕ) (x : V) : SchwartzCutoff Ψ m x = es m x • Ψ x := rfl

lemma Th_cs (Ψ : 𝓢(V, ℂ)) (m : ℕ) : HasCompactSupport (SchwartzCutoff Ψ m) := (hasCompactSupport_es m).smul_right

lemma Th_semi (Ψ : 𝓢(V, ℂ)) (k j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    SchwartzMap.seminorm ℂ k j (SchwartzCutoff Ψ m - Ψ) ≤ C / ((m : ℝ) + 1) := by
  choose B hB0 hB using fun i => exists_bound_iteratedFDeriv_scaledCutoff (V := V) i
  set S : ℕ → ℝ := fun i => SchwartzMap.seminorm ℂ (k + 1) i Ψ
  have hS : ∀ i, 0 ≤ S i := fun i => apply_nonneg _ _
  set C : ℝ := (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i * S (j - i)) + S j
  have hC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 i)) (hS _)) (hS j)
  refine ⟨C, hC, fun m => ?_⟩
  have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine SchwartzMap.seminorm_le_bound ℂ k j _ (div_nonneg hC h0.le) fun x => ?_
  by_cases hx : ‖x‖ < (m : ℝ) + 1
  · have ev : (⇑(SchwartzCutoff Ψ m - Ψ)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      have : ∀ᶠ y in 𝓝 x, ‖y‖ < (m : ℝ) + 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const hx
      filter_upwards [this] with y hy
      simp [Th_apply, scaledCutoff_eq_one m hy]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ ev j).eq_of_nhds]
    have z : iteratedFDeriv ℝ j (fun _ : V => (0 : ℂ)) x = 0 := by
      have := iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := V) (F := ℂ) (n := j)
      exact congrFun this x
    rw [z, norm_zero, mul_zero]
    exact div_nonneg hC h0.le
  · push Not at hx
    have dec : ∀ i, ‖x‖ ^ k * ‖iteratedFDeriv ℝ i Ψ x‖ ≤ S i / ((m : ℝ) + 1) := by
      intro i
      rw [le_div_iff₀ h0]
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ i Ψ x‖ * ((m : ℝ) + 1)
          ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ i Ψ x‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ i Ψ x‖ := by ring
        _ ≤ S i := SchwartzMap.le_seminorm ℂ (k + 1) i Ψ x
    have e1 : iteratedFDeriv ℝ j (⇑(SchwartzCutoff Ψ m - Ψ)) x =
        iteratedFDeriv ℝ j (fun y => es m y • Ψ y) x - iteratedFDeriv ℝ j Ψ x := by
      have : (⇑(SchwartzCutoff Ψ m - Ψ)) = (fun y => es m y • Ψ y) - ⇑Ψ := rfl
      rw [this]
      exact iteratedFDeriv_sub_apply (((contDiff_scaledCutoff m).smul (Ψ.smooth ⊤)).of_le (mod_cast le_top)).contDiffAt
        (Ψ.smooth j).contDiffAt
    have e2 := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := ∞) (n := j) (contDiff_scaledCutoff m) (Ψ.smooth ⊤) x (mod_cast le_top)
    rw [e1]
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun y => es m y • Ψ y) x - iteratedFDeriv ℝ j Ψ x‖
        ≤ ‖x‖ ^ k * ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (es m : V → ℝ) x‖ *
            ‖iteratedFDeriv ℝ (j - i) Ψ x‖) + ‖iteratedFDeriv ℝ j Ψ x‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left e2 _)) (by positivity)
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (es m : V → ℝ) x‖ *
            (‖x‖ ^ k * ‖iteratedFDeriv ℝ (j - i) Ψ x‖)) + ‖x‖ ^ k * ‖iteratedFDeriv ℝ j Ψ x‖ := by
          rw [mul_add, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i * (S (j - i) / ((m : ℝ) + 1))) + S j / ((m : ℝ) + 1) := by
          refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (dec j)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hB i m x) (Nat.cast_nonneg _)) (dec _) (by positivity)
            (mul_nonneg (Nat.cast_nonneg _) (hB0 i))
      _ = C / ((m : ℝ) + 1) := by
          simp only [C, add_div, Finset.sum_div, mul_div_assoc]

end GeneralLinearForms.Proofs₂.MatrixFourierSchwartzContinuity
