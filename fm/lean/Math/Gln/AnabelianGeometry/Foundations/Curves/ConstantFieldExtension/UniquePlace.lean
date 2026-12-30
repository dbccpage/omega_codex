import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.UniquePlaceStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Residues
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.GenusLemmas
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem exists_valuation_sum_eq_over_place {κ F K L : Type} [Field κ] [IsAlgClosed κ] [Field F] [Field K] [Field L] [Algebra κ F]
    [Algebra κ K] [Algebra K L] [Algebra F L] (hF : IsFunField κ F)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    {n : ℕ} (b : Fin n → K) (z : Fin n → F) (hb : LinearIndependent κ b) (W : HPlace κ F) :
    ∃ a : F, ∀ W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1 →
      W'.1.valuation (∑ i, algebraMap K L (b i) * algebraMap F L (z i)) = W'.1.valuation (algebraMap F L a) := by
  by_cases hz : ∀ i, z i = 0
  · exact ⟨0, fun W' _ => by simp [hz]⟩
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
  refine ⟨z j, fun W' hW => ?_⟩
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
  rw [hsplit, map_mul]
  have hsm : W'.1.valuation (∑ i, algebraMap K L (b i) * algebraMap F L (z i / z j - algebraMap κ F (c i))) <
      W'.1.valuation (algebraMap K L (∑ i, c i • b i)) := by
    rw [valuation_constant_eq_one₄ W' hB]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W'.1.valuation_le_one_iff _).2 (W'.2.1 _))).trans_lt (hr i)
  rw [Valuation.map_add_eq_of_lt_left _ hsm, valuation_constant_eq_one₄ W' hB, mul_one]

theorem exists_valuation_eq_of_mem_span₂ {κ F K L : Type} [Field κ] [IsAlgClosed κ] [Field F] [Field K] [Field L] [Algebra κ F]
    [Algebra κ K] [Algebra K L] [Algebra F L] (hF : IsFunField κ F)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    {y : L} (hy : y ∈ Submodule.span K (Set.range (algebraMap F L))) (W : HPlace κ F) :
    ∃ a : F, ∀ W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1 →
      W'.1.valuation y = W'.1.valuation (algebraMap F L a) := by
  let _ : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
  have : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq fun c => (hc c).symm
  obtain ⟨n, b, z, hb, rfl⟩ := PadicSections.V.exists_eq_sum_linearIndependent_const_mul (k := κ) hy
  exact exists_valuation_sum_eq_over_place hF hc b z hb W

theorem uniquePlaceOver_holds : UniquePlaceOver := by
  intro κ F K L _ _ _ _ _ _ _ _ hκ hF hE hc W
  have key : ∀ x : L, ∃ a a' : F, ∀ W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1 →
      W'.1.valuation x = W'.1.valuation (algebraMap F L (a / a')) := by
    intro x
    obtain ⟨y, z, hy, hz, hz0, rfl⟩ := PadicSections.V.exists_eq_div_of_mem_span_range hE x
    obtain ⟨a, ha⟩ := exists_valuation_eq_of_mem_span₂ hF hc hy W
    obtain ⟨a', ha'⟩ := exists_valuation_eq_of_mem_span₂ hF hc hz W
    exact ⟨a, a', fun W' hW => by rw [map_div₀, ha W' hW, ha' W' hW, map_div₀, map_div₀]⟩
  refine ⟨fun W₁ W₂ h₁ h₂ => Subtype.ext ?_, fun W' hW t ht => ⟨?_, fun x hx => ?_⟩⟩
  · ext x
    obtain ⟨a, a', h⟩ := key x
    have e1 : algebraMap F L (a / a') ∈ W₁.1 ↔ a / a' ∈ W.1 := by rw [← h₁]; rfl
    have e2 : algebraMap F L (a / a') ∈ W₂.1 ↔ a / a' ∈ W.1 := by rw [← h₂]; rfl
    rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, h W₁ h₁, h W₂ h₂,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, e1, e2]
  · have h1 := (valuation_le_iff_of_comap_eq₃ hW 1 t).not
    rw [map_one, map_one, not_le, not_le] at h1
    exact h1.1 ht.1
  · obtain ⟨a, a', h⟩ := key x
    rw [h W' hW] at hx ⊢
    have h1 := (valuation_le_iff_of_comap_eq₃ hW 1 (a / a')).not
    rw [map_one, map_one, not_le, not_le] at h1
    exact (valuation_le_iff_of_comap_eq₃ hW _ _).1 (ht.2 _ (h1.2 hx))
end PadicSections.G.LocalCurveModels
