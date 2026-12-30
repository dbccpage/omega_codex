import Gln.ForMathlib.ValuedLattice.RealFiltration.Metric

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {χ ψ : L → ℝ}

theorem IsBounded.step_eq_ite_of_notMem_Ioc {R a : ℝ} (h : x.IsBounded R) (ha : a ∉ Ioc (-R) R) :
    x.step a = if a ≤ -R then ⊤ else ⊥ := by
  split_ifs with low
  · exact h.top a low
  · exact h.bot a (by grind)

theorem IsFinite.integrable_layerCakeIntegrand (h : x.IsFinite) (χ : L → ℝ) :
    Integrable (layerCakeIntegrand χ x.step) := by
  obtain ⟨𝒟, finite, top, bot, steps⟩ := h.exists_stepsIn
  have locally : LocallyLipschitzOn 𝒟 χ := fun S mem =>
    ⟨0, {S}, by simp [finite.isDiscrete.nhdsWithin S mem], by simp⟩
  obtain ⟨C, lipschitzOn⟩ := locally.exists_lipschitzOnWith_of_compact finite.isCompact
  obtain ⟨ψ, lipschitz, eqOn⟩ := lipschitzOn.extend_real
  refine (x.integrable_layerCakeIntegrand lipschitz).congr (.of_forall fun a => ?_)
  simp only [layerCakeIntegrand, ← step_zero, eqOn (steps a), eqOn (stepsIn_zero top bot a)]

theorem lovasz_const_mul (c : ℝ) (χ : L → ℝ) (x : RealFiltration L) :
    lovasz (fun a => c * χ a) x = c * lovasz χ x := by
  simp only [lovasz, layerCakeIntegrand, ← integral_const_mul, mul_sub]

namespace IsFinite

variable (fin : x.IsFinite)
include fin

theorem lovasz_sum {ι : Type*} (s : Finset ι) (χ : ι → L → ℝ) :
    lovasz (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, lovasz (χ i) x := by
  simp only [lovasz, ← integral_finsetSum s fun i _ => fin.integrable_layerCakeIntegrand (χ i)]
  simp only [layerCakeIntegrand, Finset.sum_sub_distrib]

theorem lovasz_add (χ ψ : L → ℝ) : lovasz (χ + ψ) x = lovasz χ x + lovasz ψ x := by
  simpa using! fin.lovasz_sum .univ ![χ, ψ]

theorem lovasz_mono (bot : χ ⊥ = ψ ⊥) (top : χ ⊤ = ψ ⊤) (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) :
    lovasz χ x ≤ lovasz ψ x :=
  integral_mono (fin.integrable_layerCakeIntegrand χ) (fin.integrable_layerCakeIntegrand ψ)
    fun a => sub_le_sub (le a) (by grind)

theorem exists_lovasz_eq_sum :
    ∃ (s : Finset L) (c : L → ℝ), ∀ χ : L → ℝ, lovasz χ x = ∑ S ∈ s, χ S * c S := by
  classical
  obtain ⟨𝒟, finite, top, bot, steps⟩ := fin.exists_stepsIn
  lift 𝒟 to Finset L using finite with s
  let δ (S T : L) : ℝ := if T = S then 1 else 0
  refine ⟨s, fun S => lovasz (δ S) x, fun χ => ?_⟩
  have expand {T : L} (hT : T ∈ s) : ∑ S ∈ s, χ S * δ S T = χ T := by simp [δ, hT]
  calc lovasz χ x = lovasz (fun T => ∑ S ∈ s, χ S * δ S T) x := by
        simp only [lovasz, layerCakeIntegrand, expand (steps _), ← step_zero,
          expand (stepsIn_zero top bot _)]
    _ = _ := by simp only [fin.lovasz_sum, lovasz_const_mul]

theorem continuous_lovasz : Continuous (lovasz · x) := by
  obtain ⟨s, c, eq_sum⟩ := fin.exists_lovasz_eq_sum
  simp only [eq_sum]
  fun_prop

end IsFinite

variable (x y) (S : L)

@[irreducible] noncomputable instance instInnerReal : Inner ℝ (RealFiltration L) :=
  ⟨fun x y => lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x⟩

unseal instInnerReal

theorem inner_eq_lovasz_lovasz : ⟪x, y⟫ = lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x := rfl

theorem inner_indicator_eq_lovasz_val_inf : ⟪indicator S, x⟫ = lovasz (fun U => val (S ⊓ U)) x :=
  (lovasz_indicator ..).trans (by simp [lovasz, layerCakeIntegrand])

theorem inner_eq_lovasz : ⟪x, y⟫ = lovasz (fun S => ⟪indicator S, y⟫) x := by
  simp only [inner_eq_lovasz_lovasz x, inner_indicator_eq_lovasz_val_inf]

theorem inner_indicator_top : ⟪indicator (⊤ : L), x⟫ = x.mean := by
  simp [inner_indicator_eq_lovasz_val_inf, mean]

theorem inner_indicator_bot : ⟪indicator (⊥ : L), x⟫ = 0 := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz, layerCakeIntegrand]

protected theorem inner_smul_left (t : ℝ≥0) : ⟪t • x, y⟫ = t * ⟪x, y⟫ := lovasz_smul ..

theorem integrable_layerCakeIntegrand_val_inf (x : RealFiltration L) (S : L) :
    Integrable (layerCakeIntegrand (fun U => val (S ⊓ U)) x.step) :=
  x.integrable_layerCakeIntegrand (lipschitzWith_val_inf S)

theorem layerCakeIntegrand_inner_eq_integral_levelGap :
    layerCakeIntegrand (⟪indicator ·, y⟫) x.step =
      fun a => ∫ b, (levelGap x 0 + levelGap 0 y - levelGap x y) (a, b) := by
  let f (S : L) := layerCakeIntegrand (fun T => val (S ⊓ T)) y.step
  have gaps (a b) :
      (levelGap x 0 + levelGap 0 y - levelGap x y) (a, b) = f (x.step a) b - f (step 0 a) b := by
    simp only [f, layerCakeIntegrand, levelGap, relVal, step_zero, Pi.add_apply, Pi.sub_apply]
    grind [inf_top_eq, top_inf_eq, inf_bot_eq, bot_inf_eq, val_bot, inf_comm]
  simp only [gaps, f, integral_sub, integrable_layerCakeIntegrand_val_inf,
    inner_indicator_eq_lovasz_val_inf, step_zero]
  rfl

theorem integrable_layerCakeIntegrand_inner_indicator :
    Integrable (layerCakeIntegrand (fun S => ⟪indicator S, y⟫) x.step) := by
  rw [layerCakeIntegrand_inner_eq_integral_levelGap]
  exact (((x.integrable_levelGap 0).add (integrable_levelGap 0 y)).sub
    (x.integrable_levelGap y)).integral_prod_left

protected theorem inner_def : ⟪x, y⟫ = (dist x 0 ^ 2 + dist 0 y ^ 2 - dist x y ^ 2) / 2 := by
  rw [inner_eq_lovasz, lovasz, layerCakeIntegrand_inner_eq_integral_levelGap, ← integral_prod] <;>
    simp only [← Measure.volume_eq_prod, dist_sq_eq_integral, integral_sub', integral_add',
      Integrable.add, Integrable.sub, integrable_levelGap]
  ring

protected theorem inner_comm : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [RealFiltration.inner_def, dist_comm, add_comm]

protected theorem dist_sq_eq_inner : dist x y ^ 2 = ⟪x, x⟫ + ⟪y, y⟫ - 2 * ⟪x, y⟫ := by
  simp only [RealFiltration.inner_def, dist_self, dist_comm (0 : RealFiltration L)]
  ring

theorem inner_translate (c : ℝ) : ⟪x, y.translate c⟫ = ⟪x, y⟫ + c * x.mean := by
  rw [x.inner_comm, inner_eq_lovasz,
    lovasz_translate (integrable_layerCakeIntegrand_inner_indicator ..), ← inner_eq_lovasz,
    inner_indicator_top, inner_indicator_bot, sub_zero, x.inner_comm]

theorem dist_translate_sq (c d : ℝ) : dist (x.translate c) (y.translate d) ^ 2 =
    dist x y ^ 2 + 2 * (c - d) * (x.mean - y.mean) + (c - d) ^ 2 * mass L := by
  simp only [RealFiltration.dist_sq_eq_inner, inner_translate, (translate ..).inner_comm x,
    (translate ..).inner_comm y, mean_translate, y.inner_comm x]
  ring

theorem dist_translate (c : ℝ) : dist x (x.translate c) = |c| * √(mass L) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt mass_nonneg]
  simpa [translate_zero] using dist_translate_sq x x 0 c

variable {x y} in
theorem IsInterleaved.dist_le {R : ℝ} (h : IsInterleaved x y R) (hR : 0 ≤ R) :
    dist x y ≤ R * √(mass L) := by
  rw [← abs_of_nonneg hR, ← dist_translate (x ⊓ y)]
  exact IsSortingLattice.dist_le_of_mem_Icc ⟨inf_le_left, le_inf (x.le_translate_of_nonneg hR) h.2⟩
    ⟨inf_le_right, le_inf h.symm.2 (y.le_translate_of_nonneg hR)⟩

end RealFiltration
