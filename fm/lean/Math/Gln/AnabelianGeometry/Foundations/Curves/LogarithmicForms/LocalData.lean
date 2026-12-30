import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.RiemannRochDimension
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.BasisModuloConstants
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.PointAssembly

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem hDat_holds : ExistsExpansionData := by
  intro k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd htB
  classical
  obtain ⟨b, hbi, hBb⟩ := exists_injective_places_of_isReducedNonspecial hB
  have hbB : ∀ j, B (b j) = 1 := fun j => by rw [hBb]; exact PointSumDivisor.pts_at b hbi j
  have hc : ∀ j, ∃ c : k, IsUnif (b j) (t - algebraMap k F c) := fun j =>
    htB (b j) (by rw [hbB j]; exact one_ne_zero)
  choose c hc using hc
  have hB0 : ∀ V, 0 ≤ B V := fun V => Finsupp.le_def.1 hB.1 V
  have h1 : (1 : F) ∈ LSp ((p : ℤ) • B) := by
    rw [mem_riemannRochSpace_iff_inL₃]
    intro V s hs
    rw [map_one]
    have h0 : 0 ≤ ((p : ℤ) • B) V := by
      rw [Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg (by positivity) (hB0 V)
    have := valuation_uniformizer_zpow_le_of_le hs (a := 0) (b := -(((p : ℤ) • B) V)) (by omega)
    simpa using this
  have : FiniteDimensional k (LSp ((p : ℤ) • B)) := (hg.1 _).1
  obtain ⟨gb, hgb, hspan, hind⟩ := exists_basis_modulo_constants h1 (finrank_riemannRochSpace_char_smul_nonspecial p hF hg hB)
  have ha : ∀ (r : Fin g × Fin (p - 1)) (j : Fin g), ∃ a : ℕ → k,
      IsSer (b j) (t - algebraMap k F (c j)) ((t - algebraMap k F (c j)) ^ p * gb r) a := by
    intro r j
    refine exists_isSer_of_valuation_le_one hF (hc j) (valuation_uniformizer_pow_mul_le_one (hgb r) (hc j) p ?_)
    rw [Finsupp.smul_apply, smul_eq_mul, hbB j, mul_one]
  choose a ha using ha
  exact ⟨b, c, gb, a, hbi, hBb, hc, hgb, hspan, hind, ha⟩

end G
end PadicSections
