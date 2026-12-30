import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.IndependentRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.IntegralCoefficients

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_forall_div_mem_valuationSubring {Ω : Type} [Field Ω] (w : ValuationSubring Ω) {ι : Type} [Fintype ι]
    (a : ι → Ω) (h : ∃ j, a j ≠ 0) : ∃ i₀, a i₀ ≠ 0 ∧ ∀ i, a i / a i₀ ∈ w := by
  obtain ⟨j, hj⟩ := h
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i => w.valuation (a i))
  have hc0 : a i₀ ≠ 0 := by
    intro h0
    have := hmax j
    simp only [h0, map_zero] at this
    exact hj ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  refine ⟨i₀, hc0, fun i => ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
  have hvc : w.valuation (a i₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  rw [div_le_one₀ (zero_lt_iff.2 hvc)]
  exact hmax i

theorem sum_div_smul_eq_inv_mul_sum {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {ι : Type} [Fintype ι] (a : ι → Ω) (x : ι → C.F) (c : Ω) :
    ∑ i, (a i / c) • x i = algebraMap Ω C.F c⁻¹ * ∑ i, a i • x i := by
  rw [← Algebra.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul, div_eq_inv_mul]

end PadicSections.G.Mv
