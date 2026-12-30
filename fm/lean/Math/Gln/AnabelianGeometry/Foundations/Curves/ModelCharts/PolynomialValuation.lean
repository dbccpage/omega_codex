import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.SpecialFibreValues
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section PXV
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] (W : HPlace κ L)
theorem valuation_algebraMap_eq_one_of_ne_zero₇ (e : κ) (he : e ≠ 0) : W.1.valuation (algebraMap κ L e) = 1 := by
  have h1 : W.1.valuation (algebraMap κ L e) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.1 e)
  have h2 : W.1.valuation (algebraMap κ L e⁻¹) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.1 e⁻¹)
  have h3 : W.1.valuation (algebraMap κ L e) * W.1.valuation (algebraMap κ L e⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ he, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = W.1.valuation (algebraMap κ L e) * W.1.valuation (algebraMap κ L e⁻¹) := h3.symm
    _ ≤ W.1.valuation (algebraMap κ L e) := mul_le_of_le_one_right' h2
theorem inv_aeval_monic_mem_of_not_mem (p : Polynomial κ) (hp : p.Monic) (g : L) (hg : g ∉ W.1) :
    (Polynomial.aeval g p)⁻¹ ∈ W.1 := by
  have hv : 1 < W.1.valuation g := by
    rw [← not_le, W.1.valuation_le_one_iff]; exact hg
  have hsum : W.1.valuation (∑ j ∈ Finset.range p.natDegree, algebraMap κ L (p.coeff j) * g ^ j) < W.1.valuation g ^ p.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hv))) fun j hj => ?_
    rw [map_mul, map_pow]
    calc W.1.valuation (algebraMap κ L (p.coeff j)) * W.1.valuation g ^ j ≤ W.1.valuation g ^ j :=
          mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 (W.2.1 _))
      _ < W.1.valuation g ^ p.natDegree := pow_lt_pow_right₀ hv (Finset.mem_range.1 hj)
  have hP : Polynomial.aeval g p = g ^ p.natDegree + ∑ j ∈ Finset.range p.natDegree, algebraMap κ L (p.coeff j) * g ^ j := by
    conv_lhs => rw [hp.as_sum]
    simp [Polynomial.aeval_def, Polynomial.eval₂_finsetSum]
  have hvP : W.1.valuation (Polynomial.aeval g p) = W.1.valuation g ^ p.natDegree := by
    rw [hP, Valuation.map_add_eq_of_lt_left _ (by rwa [map_pow]), map_pow]
  rw [← W.1.valuation_le_one_iff, map_inv₀, hvP]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hv.le)
theorem inv_aeval_mem_iff_eval_ne_zero (p : Polynomial κ) (g : L) (c : κ) (hv : W.1.valuation (g - algebraMap κ L c) < 1)
    (hP : Polynomial.aeval g p ≠ 0) : ((Polynomial.aeval g p)⁻¹ ∈ W.1 ↔ p.eval c ≠ 0) := by
  have hcW : algebraMap κ L c ∈ W.1 := W.2.1 c
  have hgW : g ∈ W.1 := by
    have : g = (g - algebraMap κ L c) + algebraMap κ L c := by ring
    rw [this]
    exact W.1.add_mem _ _ ((W.1.valuation_le_one_iff _).1 hv.le) hcW
  let φ : κ →+* W.1 := (algebraMap κ L).codRestrict W.1 W.2.1
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (⟨g, hgW⟩ : W.1) (φ c) (p.map φ)
  have e1 : (((p.map φ).eval (⟨g, hgW⟩ : W.1) : W.1) : L) = Polynomial.aeval g p := by
    rw [Polynomial.eval_map]
    exact Polynomial.hom_eval₂ p φ W.1.toSubring.subtype _
  have e2 : (((p.map φ).eval (φ c) : W.1) : L) = algebraMap κ L (p.eval c) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  have hD : W.1.valuation (Polynomial.aeval g p - algebraMap κ L (p.eval c)) < 1 := by
    have hq' : Polynomial.aeval g p - algebraMap κ L (p.eval c) = (g - algebraMap κ L c) * (q : L) := by
      rw [← e1, ← e2]
      exact congrArg (fun x : W.1 => (x : L)) hq
    rw [hq', map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.1.valuation_le_one_iff _).2 q.2)) hv
  have hP0 : W.1.valuation (Polynomial.aeval g p) ≠ 0 := by simpa using hP
  by_cases he : p.eval c = 0
  · rw [he, map_zero, sub_zero] at hD
    simp only [he, ne_eq, not_true_eq_false, iff_false]
    intro hin
    rw [← W.1.valuation_le_one_iff, map_inv₀] at hin
    have h1 : 1 < (W.1.valuation (Polynomial.aeval g p))⁻¹ := one_lt_inv₀ (zero_lt_iff.2 hP0) |>.2 hD
    exact absurd hin (not_le.2 h1)
  · simp only [ne_eq, he, not_false_eq_true, iff_true]
    have hc1 := valuation_algebraMap_eq_one_of_ne_zero₇ W _ he
    have hsplit : Polynomial.aeval g p = algebraMap κ L (p.eval c) + (Polynomial.aeval g p - algebraMap κ L (p.eval c)) := by ring
    have hv1 : W.1.valuation (Polynomial.aeval g p) = 1 := by
      rw [hsplit, Valuation.map_add_eq_of_lt_left _ (by rw [hc1]; exact hD), hc1]
    rw [← W.1.valuation_le_one_iff, map_inv₀, hv1, inv_one]
end PXV
end PadicSections.G.LocalCurveModels
