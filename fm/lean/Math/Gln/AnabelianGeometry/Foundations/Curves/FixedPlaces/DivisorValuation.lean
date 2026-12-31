import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.PlacesAboveStatements
import Gln.AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrderDivisors
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.TrivialDivisorPower
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.VanishingRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem exists_uniformizer_of_isFunField (hF : IsFunField k L) (V : HPlace k L) : ∃ t, IsUnif V t :=
  (PadicSections.V.CBaseT_base k L hF).2.1 V

theorem exists_isDivOf_of_ne_zero (hF : IsFunField k L) {y : L} (hy : y ≠ 0) : ∃ D : HDiv k L, IsDivOf k L y D :=
  (PadicSections.V.CBaseT_base k L hF).2.2.1 y hy

theorem place_deg_eq_one (hF : IsFunField k L) (V : HPlace k L) : V.deg = 1 :=
  (PadicSections.V.CBaseT_base k L hF).2.2.2.2.2.1 V

theorem le_divisor_of_orderGe (hF : IsFunField k L) {V : HPlace k L} {y : L} {D : HDiv k L}
    (hD : IsDivOf k L y D) {m : ℕ} (h : HasOrderGeAt V y m) : (m : ℤ) ≤ D V := by
  obtain ⟨t, ht⟩ := exists_uniformizer_of_isFunField hF V
  have h1 := h t ht
  rw [hD V t ht, ← zpow_natCast] at h1
  exact (PadicSections.G.ResidueValueDivisor.zpow_unif_le_iff ht _ _).1 h1

theorem orderGe_of_le_divisor (hF : IsFunField k L) {V : HPlace k L} {y : L} {D : HDiv k L}
    (hD : IsDivOf k L y D) {m : ℕ} (h : (m : ℤ) ≤ D V) : HasOrderGeAt V y m := by
  intro t ht
  rw [hD V t ht, ← zpow_natCast]
  exact (PadicSections.G.ResidueValueDivisor.zpow_unif_le_iff ht _ _).2 h

theorem divisor_eq_zero_of_valuation_eq_one (hF : IsFunField k L) {V : HPlace k L} {y : L} {D : HDiv k L}
    (hD : IsDivOf k L y D) (h : V.1.valuation y = 1) : D V = 0 := by
  obtain ⟨t, ht⟩ := exists_uniformizer_of_isFunField hF V
  have h1 := hD V t ht
  rw [h, ← zpow_zero (V.1.valuation t)] at h1
  exact (PadicSections.G.ResidueValueDivisor.zpow_unif_inj ht h1).symm

theorem divisor_eq_one_of_hasPoleOrderAt_neg_one (hF : IsFunField k L) {V : HPlace k L} {y : L} {D : HDiv k L}
    (hD : IsDivOf k L y D) (h : HasPoleOrderAt V y (-1)) : D V = 1 := by
  obtain ⟨t, ht⟩ := exists_uniformizer_of_isFunField hF V
  have h1 := hD V t ht
  rw [h t ht, neg_neg] at h1
  exact (PadicSections.G.ResidueValueDivisor.zpow_unif_inj ht h1).symm

theorem divisor_nonneg_of_mem (hF : IsFunField k L) {V : HPlace k L} {y : L} {D : HDiv k L}
    (hD : IsDivOf k L y D) (h : y ∈ V.1) : 0 ≤ D V := by
  obtain ⟨t, ht⟩ := exists_uniformizer_of_isFunField hF V
  have h1 : V.1.valuation y ≤ 1 := (V.1.valuation_le_one_iff y).2 h
  rw [hD V t ht, ← zpow_zero (V.1.valuation t)] at h1
  exact (PadicSections.G.ResidueValueDivisor.zpow_unif_le_iff ht _ _).1 h1

theorem mem_of_divisor_nonneg (hF : IsFunField k L) {V : HPlace k L} {y : L} {D : HDiv k L}
    (hD : IsDivOf k L y D) (h : 0 ≤ D V) : y ∈ V.1 := by
  obtain ⟨t, ht⟩ := exists_uniformizer_of_isFunField hF V
  rw [← V.1.valuation_le_one_iff, hD V t ht, ← zpow_zero (V.1.valuation t)]
  exact (PadicSections.G.ResidueValueDivisor.zpow_unif_le_iff ht _ _).2 h

theorem one_le_divisor_of_valuation_lt_one (hF : IsFunField k L) {V : HPlace k L} {y : L} {D : HDiv k L}
    (hD : IsDivOf k L y D) (h : V.1.valuation y < 1) : 1 ≤ D V := by
  obtain ⟨t, ht⟩ := exists_uniformizer_of_isFunField hF V
  have h1 := ht.2 y h
  rw [hD V t ht] at h1
  have h3 : V.1.valuation t ^ (D V) ≤ V.1.valuation t ^ (1 : ℤ) := by rw [zpow_one]; exact h1
  exact (PadicSections.G.ResidueValueDivisor.zpow_unif_le_iff ht _ _).1 h3
end

end HR
end G
end PadicSections
