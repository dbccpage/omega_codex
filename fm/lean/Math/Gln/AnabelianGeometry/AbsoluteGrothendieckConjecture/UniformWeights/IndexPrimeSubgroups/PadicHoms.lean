import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem co_dvd_iff (z : ℤ_[p]) : (p : ℤ_[p]) ∣ z ↔ PadicInt.toZMod z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem co_p_ne : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem co_hom_one {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p V l) : l 1 = 0 := by
  have := hl.2 1 V.one_mem 1 V.one_mem
  rw [mul_one] at this
  linear_combination -this

theorem co_hom_inv {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p V l) {y : F} (hy : y ∈ V) :
    l y⁻¹ = - l y := by
  have := hl.2 y hy y⁻¹ (V.inv_mem hy)
  rw [mul_inv_cancel, co_hom_one p hl] at this
  linear_combination -this

theorem co_hom_pow {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p V l) {y : F} (hy : y ∈ V) (k : ℕ) :
    l (y ^ k) = k * l y := by
  induction k with
  | zero => simp [co_hom_one p hl]
  | succ k ih => rw [pow_succ, hl.2 _ (V.pow_mem hy k) _ hy, ih]; push_cast; ring

theorem co_hom_conj {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p V l) {x y : F} (hx : x ∈ V) (hy : y ∈ V) :
    l (x * y * x⁻¹) = l y := by
  rw [hl.2 _ (V.mul_mem hx hy) _ (V.inv_mem hx), hl.2 _ hx _ hy, co_hom_inv p hl hx]; ring

theorem co_div {W N : Subgroup F} {m : F → ℤ_[p]} (hm : IsContinuousHomKilling p W N m) (hd : ∀ y ∈ W, (p : ℤ_[p]) ∣ m y) :
    ∃ m' : F → ℤ_[p], IsContinuousHomKilling p W N m' ∧ ∀ y ∈ W, m y = p * m' y := by
  classical
  let m' : F → ℤ_[p] := fun y => if h : y ∈ W then Classical.choose (hd y h) else 0
  have hm' : ∀ y ∈ W, m y = p * m' y := fun y hy => by
    simp only [m', hy, dif_pos]; exact Classical.choose_spec (hd y hy)
  have hp0 := co_p_ne p
  refine ⟨m', ⟨⟨?_, fun y hy z hz => ?_⟩, fun y hy => ?_⟩, hm'⟩
  · rw [continuousOn_iff_continuous_restrict]
    have hc := continuousOn_iff_continuous_restrict.1 hm.1.1
    rw [continuous_iff_continuousAt]
    intro w
    have hcw := hc.continuousAt (x := w)
    rw [ContinuousAt, Metric.tendsto_nhds] at hcw ⊢
    intro ε hε
    have hpp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    filter_upwards [hcw (ε / p) (div_pos hε hpp)] with w' hw'
    simp only [Set.restrict_apply, dist_eq_norm] at hw' ⊢
    have e : m w' - m w = p * (m' w' - m' w) := by rw [hm' _ w'.2, hm' _ w.2]; ring
    rw [e, norm_mul, PadicInt.norm_p] at hw'
    rw [lt_div_iff₀ hpp] at hw'
    have : (p : ℝ)⁻¹ * ‖m' w' - m' w‖ * p = ‖m' w' - m' w‖ := by field_simp
    linarith
  · have e := hm.1.2 y hy z hz
    rw [hm' _ (W.mul_mem hy hz), hm' _ hy, hm' _ hz, ← mul_add] at e
    exact mul_left_cancel₀ hp0 e
  · by_cases hyW : y ∈ W
    · have e := hm' y hyW
      rw [hm.2 y hy] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hp0
    · simp [m', hyW]

end

end
end AbsoluteGrothendieck.UniformWeights.Core
