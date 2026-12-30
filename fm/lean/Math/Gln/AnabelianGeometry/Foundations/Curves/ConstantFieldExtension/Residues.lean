import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Statements
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem exists_constant_valuation_sub_lt_one₂ {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : IsFunField κ F)
    (W : HPlace κ F) {u : F} (hu : u ∈ W.1) : ∃ c : κ, W.1.valuation (u - algebraMap κ F c) < 1 := by
  have hd : W.deg = 1 := (PadicSections.V.CBaseT_base κ F hF).2.2.2.2.2.1 W
  unfold HPlace.deg at hd
  let v : W.ring ⧸ (W.max).comap W.ring.subtype := Submodule.Quotient.mk ⟨1, W.1.one_mem⟩
  have hv : v ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have h' : W.1.valuation (1 : F) < 1 := h
    simp at h'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 hd (Submodule.Quotient.mk ⟨u, hu⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h' : W.1.valuation (c • (1 : F) - u) < 1 := hc
  rw [Valuation.map_sub_swap, Algebra.algebraMap_eq_smul_one]
  exact h'

theorem valuation_le_iff_of_comap_eq₃ {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra K L]
    [Algebra F L] {W : HPlace κ F} {W' : HPlace K L} (hW : W'.1.comap (algebraMap F L) = W.1) (a y : F) :
    W.1.valuation a ≤ W.1.valuation y ↔ W'.1.valuation (algebraMap F L a) ≤ W'.1.valuation (algebraMap F L y) := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have hy' : algebraMap F L y ≠ 0 := (map_ne_zero _).2 hy
    have e1 : W.1.valuation a ≤ W.1.valuation y ↔ a / y ∈ W.1 := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))]
    have e2 : W'.1.valuation (algebraMap F L a) ≤ W'.1.valuation (algebraMap F L y) ↔
        algebraMap F L (a / y) ∈ W'.1 := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy'))]
    rw [e1, e2, ← hW]
    rfl

theorem valuation_constant_eq_one₄ {K L : Type} [Field K] [Field L] [Algebra K L] (W' : HPlace K L) {b : K} (hb : b ≠ 0) :
    W'.1.valuation (algebraMap K L b) = 1 := by
  have h1 : W'.1.valuation (algebraMap K L b) ≤ 1 := (W'.1.valuation_le_one_iff _).2 (W'.2.1 b)
  have h2 : W'.1.valuation (algebraMap K L b⁻¹) ≤ 1 := (W'.1.valuation_le_one_iff _).2 (W'.2.1 b⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : W'.1.valuation (algebraMap K L b) ≠ 0 := by simpa using hb
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem valuation_sum_le_iff_forall_le {κ F K L : Type} [Field κ] [IsAlgClosed κ] [Field F] [Field K] [Field L] [Algebra κ F]
    [Algebra κ K] [Algebra K L] [Algebra F L] (hF : IsFunField κ F)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    {n : ℕ} (b : Fin n → K) (z : Fin n → F) (hb : LinearIndependent κ b)
    (W : HPlace κ F) (W' : HPlace K L) (hW : W'.1.comap (algebraMap F L) = W.1) (y : F) :
    (W'.1.valuation (∑ i, algebraMap K L (b i) * algebraMap F L (z i)) ≤ W'.1.valuation (algebraMap F L y) ↔
      ∀ i, W.1.valuation (z i) ≤ W.1.valuation y) := by
  by_cases hz : ∀ i, z i = 0
  · simp [hz]
  push Not at hz
  obtain ⟨i0, hi0⟩ := hz
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => W.1.valuation (z i)) hne
  have hzj : z j ≠ 0 := by
    intro h0
    have := hj i0 (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hi0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hu : ∀ i, z i / z j ∈ W.1 := fun i => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hzj))]
    exact hj i (Finset.mem_univ _)
  choose c hcr using fun i => exists_constant_valuation_sub_lt_one₂ hF W (hu i)
  have hcj : c j ≠ 0 := by
    intro h0
    have := hcr j
    rw [h0, map_zero, sub_zero, div_self hzj, map_one] at this
    exact lt_irrefl _ this
  have hB : (∑ i, c i • b i) ≠ 0 := by
    intro h0
    exact hcj (Fintype.linearIndependent_iff.1 hb c h0 j)
  have hr : ∀ i, W'.1.valuation (algebraMap F L (z i / z j - algebraMap κ F (c i))) < 1 := fun i => by
    have h1 := (valuation_le_iff_of_comap_eq₃ hW 1 (z i / z j - algebraMap κ F (c i))).not
    rw [map_one, map_one, not_le, not_le] at h1
    exact h1.1 (hcr i)
  have hsplit : ∑ i, algebraMap K L (b i) * algebraMap F L (z i) = algebraMap F L (z j) *
      (algebraMap K L (∑ i, c i • b i) + ∑ i, algebraMap K L (b i) * algebraMap F L (z i / z j - algebraMap κ F (c i))) := by
    rw [mul_add, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, map_div₀, hc, Algebra.smul_def, map_mul]
    have hzj' : algebraMap F L (z j) ≠ 0 := (map_ne_zero _).2 hzj
    field_simp
    ring
  have hval : W'.1.valuation (∑ i, algebraMap K L (b i) * algebraMap F L (z i)) =
      W'.1.valuation (algebraMap F L (z j)) := by
    rw [hsplit, map_mul]
    have hsm : W'.1.valuation (∑ i, algebraMap K L (b i) * algebraMap F L (z i / z j - algebraMap κ F (c i))) <
        W'.1.valuation (algebraMap K L (∑ i, c i • b i)) := by
      rw [valuation_constant_eq_one₄ W' hB]
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((W'.1.valuation_le_one_iff _).2 (W'.2.1 _))).trans_lt (hr i)
    rw [Valuation.map_add_eq_of_lt_left _ hsm, valuation_constant_eq_one₄ W' hB, mul_one]
  rw [hval, ← valuation_le_iff_of_comap_eq₃ hW]
  exact ⟨fun h i => (hj i (Finset.mem_univ _)).trans h, fun h => h j⟩
theorem valuationOfIndependentSum_holds : ValuationOfIndependentSum := by
  intro κ F K L _ _ _ _ _ _ _ _ hκ hF hc n b z hb W W' hW y
  exact valuation_sum_le_iff_forall_le hF hc b z hb W W' hW y
end PadicSections.G.LocalCurveModels
