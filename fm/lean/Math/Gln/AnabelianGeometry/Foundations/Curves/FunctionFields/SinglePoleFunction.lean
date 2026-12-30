import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldNonGapPole

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_single [IsAlgClosed k] (hF : IsFunField k F) (y : HPlace k F) (m : ℤ) :
    HDiv.deg (Finsupp.single y m) = m := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), PadicSections.V.CPDeg1_main k F hF y]
  simp

theorem g0_le [IsAlgClosed k] (hF : IsFunField k F) {gL : ℕ} (hg : IsGenus k F gL) :
    ∃ g0 : ℕ, g0 ≤ gL ∧ (∀ E : HDiv k F, FiniteDimensional k (LSp E)) ∧
      ∀ E : HDiv k F, 2 * (g0 : ℤ) - 1 ≤ HDiv.deg E →
        (Module.finrank k (LSp E) : ℤ) = HDiv.deg E + 1 - g0 := by
  obtain ⟨g0, hfin, hrr⟩ := exists_genus_riemannRoch_large_degree₂ hF
  refine ⟨g0, ?_, hfin, hrr⟩
  obtain ⟨-, -, -, -, hinf, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨y⟩ : Nonempty (HPlace k F) := Infinite.nonempty _
  have h1 := hrr (Finsupp.single y (2 * (g0 : ℤ))) (by rw [deg_single hF]; omega)
  have h2 := (hg.1 (Finsupp.single y (2 * (g0 : ℤ)))).2
  rw [deg_single hF] at h1 h2
  omega

theorem gapPole [IsAlgClosed k] (hF : IsFunField k F) {gL : ℕ} (hg : IsGenus k F gL)
    (y : HPlace k F) (m : ℕ) (hm : 2 * gL + 1 ≤ m) :
    ∃ h ∈ LSp (Finsupp.single y (m : ℤ)), h ≠ 0 ∧ UltralimitFunctionField.PolesAre h (Finsupp.single y (m : ℤ)) ∧
      h ∉ y.1 := by
  classical
  obtain ⟨g0, hg0, hfin, hrr⟩ := g0_le hF hg
  obtain ⟨h, h1, h2⟩ := exists_mem_riemannRochSpace_notMem_sub_single₂ hF (Finsupp.single y (m : ℤ)) y hfin hrr
    (by rw [deg_single hF]; omega)
  have hne : h ≠ 0 := by
    rintro rfl
    exact h2 (Submodule.zero_mem _)
  obtain ⟨t, ht, hlt⟩ := valuation_gt_of_notMem_riemannRochSpace_sub_single h1 h2
  rw [Finsupp.single_eq_same] at hlt
  obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨D, hD⟩ := hdiv h hne
  have hIn := mem_riemannRochSpace_iff_inL₃.1 h1
  have hDy : D y = -(m : ℤ) := by
    have a := hIn y t ht
    rw [hD y t ht, Finsupp.single_eq_same, ResidueValueDivisor.zpow_unif_le_iff ht] at a
    have b : ¬ (y.1.valuation t ^ D y ≤ y.1.valuation t ^ (-((m : ℤ) - 1))) := by
      rw [← hD y t ht]; exact not_le.2 hlt
    rw [ResidueValueDivisor.zpow_unif_le_iff ht] at b
    omega
  have hDV : ∀ V, V ≠ y → 0 ≤ D V := by
    intro V hV
    obtain ⟨s, hs⟩ := hu V
    have a := hIn V s hs
    rw [hD V s hs, Finsupp.single_apply, if_neg (Ne.symm hV), neg_zero,
      ResidueValueDivisor.zpow_unif_le_iff hs] at a
    exact a
  refine ⟨h, h1, hne, ⟨D, hD, ?_⟩, ?_⟩
  · ext V
    simp only [UltralimitFunctionField.poleDiv, Finsupp.mapRange_apply, Finsupp.single_apply]
    by_cases hV : y = V
    · subst hV
      rw [if_pos rfl, hDy]
      omega
    · rw [if_neg hV]
      have := hDV V (Ne.symm hV)
      omega
  · intro hy
    have hle : y.1.valuation h ≤ 1 := (y.1.valuation_le_one_iff h).2 hy
    have h1' : (1 : _) ≤ y.1.valuation t ^ (-((m : ℤ) - 1)) := by
      rw [← zpow_zero (y.1.valuation t)]
      exact (ResidueValueDivisor.zpow_unif_le_iff ht _ _).2 (by omega)
    exact absurd (lt_of_le_of_lt h1' hlt) (not_lt.2 hle)

end FunctionFieldNonGapPole
end G
end PadicSections
