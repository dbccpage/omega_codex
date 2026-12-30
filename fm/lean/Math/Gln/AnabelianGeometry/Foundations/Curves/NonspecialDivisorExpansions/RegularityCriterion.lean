import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzero
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem constantCoeff_expansion_entry {g : ℕ} (p : ℕ) (j : Fin g) (s : ℕ) (a : ℕ → k) :
    MvPowerSeries.constantCoeff (HPsEnt p j s a) = a s := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change HPsEnt p j s a 0 = a s
  simp [HPsEnt]

theorem seriesExpansion_add {V : HPlace k F} {u f h : F} {a b : ℕ → k}
    (hf : IsSer V u f a) (hh : IsSer V u h b) : IsSer V u (f + h) (fun n => a n + b n) := by
  intro n
  have e : f + h - ∑ i ∈ Finset.range n, algebraMap k F (a i + b i) * u ^ i =
      (f - ∑ i ∈ Finset.range n, algebraMap k F (a i) * u ^ i) +
        (h - ∑ i ∈ Finset.range n, algebraMap k F (b i) * u ^ i) := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
  rw [e]
  exact (V.1.valuation.map_add _ _).trans (max_le (hf n) (hh n))

theorem seriesExpansion_smul {V : HPlace k F} {u f : F} {a : ℕ → k} (c : k)
    (hf : IsSer V u f a) : IsSer V u (algebraMap k F c * f) (fun n => c * a n) := by
  intro n
  have e : algebraMap k F c * f - ∑ i ∈ Finset.range n, algebraMap k F (c * a i) * u ^ i =
      algebraMap k F c * (f - ∑ i ∈ Finset.range n, algebraMap k F (a i) * u ^ i) := by
    simp only [map_mul, mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hf n)

theorem seriesExpansion_zero (V : HPlace k F) (u : F) : IsSer V u 0 (fun _ => 0) := by
  intro n; simp

theorem seriesExpansion_sum {ι : Type} (s : Finset ι) {V : HPlace k F} {u : F} (f : ι → F)
    (a : ι → ℕ → k) (μ : ι → k) (h : ∀ i, IsSer V u (f i) (a i)) :
    IsSer V u (∑ i ∈ s, algebraMap k F (μ i) * f i) (fun n => ∑ i ∈ s, μ i * a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using seriesExpansion_zero V u
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact seriesExpansion_add (seriesExpansion_smul (μ x) (h x)) ih

theorem valuation_le_one_of_expansion_coeff_eq_zero {V : HPlace k F} {u f : F} {a : ℕ → k} (p : ℕ) (hu : IsUnif V u)
    (hs : IsSer V u (u ^ p * f) a) (h0 : ∀ s < p, a s = 0) : V.1.valuation f ≤ 1 := by
  have hle := hs p
  have e : ∑ i ∈ Finset.range p, algebraMap k F (a i) * u ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h0 i (Finset.mem_range.1 hi)]; simp
  rw [e, sub_zero, map_mul, map_pow] at hle
  have hx : V.1.valuation u ^ p ≠ 0 := pow_ne_zero _ (Voc_unif_ne_zero V hu)
  calc V.1.valuation f = ((V.1.valuation u ^ p)⁻¹ * V.1.valuation u ^ p) * V.1.valuation f := by
        rw [inv_mul_cancel₀ hx, one_mul]
    _ = (V.1.valuation u ^ p)⁻¹ * (V.1.valuation u ^ p * V.1.valuation f) := mul_assoc _ _ _
    _ ≤ (V.1.valuation u ^ p)⁻¹ * V.1.valuation u ^ p := mul_le_mul' le_rfl hle
    _ = 1 := inv_mul_cancel₀ hx

end G
end PadicSections

end
