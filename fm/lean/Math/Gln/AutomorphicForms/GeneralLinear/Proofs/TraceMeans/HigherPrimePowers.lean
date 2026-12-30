import Gln.AutomorphicForms.GeneralLinear.TraceMeans.Statement

open Filter Topology Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TraceMeansOrthogonality

theorem log_sum {ι : Type} (Q : ι → ℝ) (h2 : ∀ v, 2 ≤ Q v) (hs : ∀ s : ℝ, 1 < s → Summable fun v => Q v ^ (-s))
    (σ : ℝ) (hσ : 1 < σ) : Summable fun v => Real.log (Q v) * Q v ^ (-σ) := by
  have hε : 0 < (σ - 1) / 2 := by linarith
  refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_)
    ((hs ((σ + 1) / 2) (by linarith)).mul_left (1 / ((σ - 1) / 2)))
  · have := h2 v
    exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
  · have h := h2 v
    have h0 : 0 < Q v := by linarith
    have h1 := Real.log_le_rpow_div h0.le hε
    calc Real.log (Q v) * Q v ^ (-σ) ≤ (Q v ^ ((σ - 1) / 2) / ((σ - 1) / 2)) * Q v ^ (-σ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h0.le _)
      _ = 1 / ((σ - 1) / 2) * (Q v ^ ((σ - 1) / 2) * Q v ^ (-σ)) := by ring
      _ = _ := by rw [← Real.rpow_add h0]; congr 2; ring

theorem tail {ι : Type} (Q : ι → ℝ) (h2 : ∀ v, 2 ≤ Q v) (hs : ∀ s : ℝ, 1 < s → Summable fun v => Q v ^ (-s))
    (N : ℝ) (hN : 0 ≤ N) : ∃ M : ι × ℕ+ → ℝ, Summable M ∧ (∀ p, 0 ≤ M p) ∧ ∀ (v : ι) (j : ℕ+) (σ : ℝ), 1 < σ → j ≠ 1 →
      N * Real.log (Q v) * (Q v ^ (j : ℕ)) ^ (-σ) ≤ M (v, j) := by
  have hq0 : ∀ v, 0 < Q v := fun v => by have := h2 v; linarith
  have hA : Summable fun v => N * (2 * Q v ^ (-(3 / 2 : ℝ))) := ((hs (3 / 2) (by norm_num)).mul_left 2).mul_left N
  have hB : Summable fun j : ℕ+ => 4 * (1 / 2 : ℝ) ^ (j : ℕ) :=
    (summable_geometric_two.comp_injective PNat.coe_injective).mul_left 4
  have hA0 : ∀ v, 0 ≤ N * (2 * Q v ^ (-(3 / 2 : ℝ))) := fun v =>
    mul_nonneg hN (mul_nonneg (by norm_num) (Real.rpow_nonneg (hq0 v).le _))
  have hB0 : ∀ j : ℕ+, 0 ≤ 4 * (1 / 2 : ℝ) ^ (j : ℕ) := fun j => by positivity
  refine ⟨fun p => N * (2 * Q p.1 ^ (-(3 / 2 : ℝ))) * (4 * (1 / 2 : ℝ) ^ (p.2 : ℕ)),
    hA.mul_of_nonneg hB hA0 hB0, fun p => mul_nonneg (hA0 _) (hB0 _), fun v j σ hσ hj => ?_⟩
  have h := h2 v
  have h0 := hq0 v
  have hj2 : 2 ≤ (j : ℕ) := by
    have h1 := j.pos
    have h3 : (j : ℕ) ≠ 1 := fun e => hj (PNat.coe_eq_one_iff.mp e)
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hj2
  have hl0 : 0 ≤ Real.log (Q v) := Real.log_nonneg (by linarith)
  have hQj : 1 ≤ Q v ^ (j : ℕ) := one_le_pow₀ (by linarith)
  have a1 : (Q v ^ (j : ℕ)) ^ (-σ) ≤ (Q v ^ (j : ℕ))⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hQj (by linarith)
  have a2 : (Q v ^ (j : ℕ))⁻¹ ≤ (Q v ^ 2)⁻¹ * (4 * (1 / 2 : ℝ) ^ (j : ℕ)) := by
    have e : (4 * (1 / 2 : ℝ) ^ (j : ℕ)) = (2 ^ i)⁻¹ := by
      rw [hi, pow_add]; simp only [one_div, inv_pow]; ring
    rw [e, hi, pow_add, mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h i)) (by positivity)
  have a3 : Real.log (Q v) * (Q v ^ 2)⁻¹ ≤ 2 * Q v ^ (-(3 / 2 : ℝ)) := by
    have h1 := Real.log_le_rpow_div h0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    have e : (Q v ^ 2)⁻¹ = Q v ^ (-(2 : ℝ)) := by rw [Real.rpow_neg h0.le, Real.rpow_two]
    rw [e]
    calc Real.log (Q v) * Q v ^ (-(2 : ℝ)) ≤ (Q v ^ (1 / 2 : ℝ) / (1 / 2)) * Q v ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h0.le _)
      _ = 2 * (Q v ^ (1 / 2 : ℝ) * Q v ^ (-(2 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add h0]; norm_num
  calc N * Real.log (Q v) * (Q v ^ (j : ℕ)) ^ (-σ)
      ≤ N * Real.log (Q v) * ((Q v ^ 2)⁻¹ * (4 * (1 / 2 : ℝ) ^ (j : ℕ))) :=
        mul_le_mul_of_nonneg_left (a1.trans a2) (mul_nonneg hN hl0)
    _ = N * (Real.log (Q v) * (Q v ^ 2)⁻¹) * (4 * (1 / 2 : ℝ) ^ (j : ℕ)) := by ring
    _ ≤ N * (2 * Q v ^ (-(3 / 2 : ℝ))) * (4 * (1 / 2 : ℝ) ^ (j : ℕ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 hN) (hB0 j)

theorem split {ι : Type} (M : ι × ℕ+ → ℝ) (hM : Summable M) (hM0 : ∀ p, 0 ≤ M p) (g : ℝ → ι × ℕ+ → ℂ) (F : ℝ → ℂ) (c : ℂ)
    (hg : ∀ σ, 1 < σ → HasSum (g σ) (F σ)) (hb : ∀ σ, 1 < σ → ∀ v j, j ≠ 1 → ‖g σ (v, j)‖ ≤ M (v, j))
    (hF : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * F σ) (𝓝[>] 1) (𝓝 c)) :
    Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * ∑' v, g σ (v, 1)) (𝓝[>] 1) (𝓝 c) := by
  set r : ℝ → ι × ℕ+ → ℂ := fun σ p => if p.2 = 1 then 0 else g σ p with hr
  have hrb : ∀ σ, 1 < σ → ∀ p, ‖r σ p‖ ≤ M p := fun σ hσ p => by
    by_cases h : p.2 = 1
    · simp [hr, h, hM0 p]
    · simpa [hr, h] using hb σ hσ p.1 p.2 h
  have hR : ∀ σ, 1 < σ → ‖∑' p, r σ p‖ ≤ ∑' p, M p := fun σ hσ => tsum_of_norm_bounded hM.hasSum (hrb σ hσ)
  have hid : ∀ σ, 1 < σ → ∑' v, g σ (v, 1) = F σ - ∑' p, r σ p := fun σ hσ => by
    have hs : Summable (r σ) := Summable.of_norm_bounded hM (hrb σ hσ)
    have h1 := ((hg σ hσ).sub hs.hasSum).tsum_eq
    rw [← h1]
    have inj : Function.Injective (fun v : ι => ((v, 1) : ι × ℕ+)) := fun x y e => (Prod.mk.inj e).1
    have := inj.tsum_eq (f := fun p => g σ p - r σ p) (fun p hp => by
      by_cases h : p.2 = 1
      · exact ⟨p.1, by rw [← h]⟩
      · exact absurd (by simp [hr, h]) hp)
    rw [← this]
    simp [hr]
  have h0 : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * ∑' p, r σ p) (𝓝[>] 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl : Tendsto (fun σ : ℝ => |σ - 1| * ∑' p, M p) (𝓝[>] 1) (𝓝 0) :=
      ((by fun_prop : Continuous fun σ : ℝ => |σ - 1| * ∑' p, M p).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hR σ hσ) (abs_nonneg _)
  have := hF.sub h0
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [hid σ hσ]; ring

end GeneralLinearForms.Proofs₂.TraceMeansOrthogonality
