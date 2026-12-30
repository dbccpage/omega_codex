import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.FiniteZeros

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem transcendental_inv_of_transcendental₂ {z : FE} (hz : Transcendental E z) : Transcendental E z⁻¹ :=
  fun h => hz (IsAlgebraic.inv_iff.1 h)

theorem finite_valuation_ne_one (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE)
    {f : FE} (hf : f ≠ 0) : {V : HPlace E FE | V.1.valuation f ≠ 1}.Finite := by
  by_cases ha : IsAlgebraic E f
  · obtain ⟨c, rfl⟩ := hF.2.2 f ha
    have hc : c ≠ 0 := by rintro rfl; exact hf (map_zero _)
    convert Set.finite_empty
    ext V
    simp [place_valuation_algebraMap_eq_one₂₆ V hc]
  · refine ((finite_zeros_of_transcendental₂ hP hZ ha).union (finite_zeros_of_transcendental₂ hP hZ (transcendental_inv_of_transcendental₂ ha))).subset ?_
    intro V hV
    simp only [Set.mem_setOf_eq] at hV
    rcases lt_or_gt_of_ne hV with h | h
    · exact Or.inl h
    · right
      simp only [Set.mem_setOf_eq, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h

theorem exists_valuation_eq_uniformizer_zpow₃ (hP : PlacesDiscretePosDegree E FE) {f : FE} (hf : f ≠ 0) (V : HPlace E FE) :
    ∃ n : ℤ, ∀ t : FE, IsUnif V t → V.1.valuation f = V.1.valuation t ^ n := by
  obtain ⟨⟨t, ht, hd⟩, -⟩ := hP V
  obtain ⟨n, hn⟩ := hd f hf
  exact ⟨n, fun t' ht' => by rw [hn, PadicSections.K.RiemannRochSubspace₂.unif_val_eq V ht ht']⟩

theorem exists_isDivOf_of_zeroDegreeBound (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE)
    {f : FE} (hf : f ≠ 0) : ∃ D : HDiv E FE, IsDivOf E FE f D := by
  classical
  choose o ho using exists_valuation_eq_uniformizer_zpow₃ hP hf
  have hsupp : (Function.support o).Finite := by
    refine (finite_valuation_ne_one hF hP hZ hf).subset ?_
    intro V hV
    obtain ⟨⟨t, ht, -⟩, -⟩ := hP V
    simp only [Function.mem_support] at hV
    show V.1.valuation f ≠ 1
    rw [ho V t ht]
    intro h1
    have a1 := (valuation_uniformizer_zpow_le_iff₃ V ht (o V) 0).1 (by rw [h1, zpow_zero])
    have a2 := (valuation_uniformizer_zpow_le_iff₃ V ht 0 (o V)).1 (by rw [h1, zpow_zero])
    omega
  exact ⟨Finsupp.ofSupportFinite o hsupp, fun V t ht => by
    rw [Finsupp.ofSupportFinite_coe]; exact ho V t ht⟩

end H
end PadicSections
