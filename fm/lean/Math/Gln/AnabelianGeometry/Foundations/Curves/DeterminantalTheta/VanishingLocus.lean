import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Level

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem exists_determinantData_genus_le_deg (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {D : C.Dv}
    (hdeg : D.deg = (C.g : ℤ) - 1) : ∃ X : DeterminantComparisonData Φ D, (C.g : ℤ) ≤ X.E.deg := by
  obtain ⟨E, h1, h2, -, h4⟩ := exists_level_ge_three_divisors hc Φ D Φ.D₀ 0
  obtain ⟨X, hX⟩ := exists_determinantComparisonData hC hc Φ hdeg E h1 h2
  exact ⟨X, hX ▸ h4⟩

theorem exists_determinantData_det_eq_mul (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {d : C.Dv → Ω} (hd : IsThetaDeterminant Φ d)
    {D : C.Dv} (hdeg : D.deg = (C.g : ℤ) - 1) :
    ∃ X : DeterminantComparisonData Φ D, X.dt = d D * X.dt₀ ∧ X.dt₀ ≠ 0 := by
  obtain ⟨X, hX⟩ := exists_determinantData_genus_le_deg hC hc Φ hdeg
  exact ⟨X, hd D X.E X.n X.f X.e X.e₀ X.me X.me₀ hdeg X.hD X.hD₀ hX, determinantComparisonData_base_det_ne_zero hC hc X⟩

theorem normalizedTheta_base_eq_one (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {d : C.Dv → Ω} (hd : IsThetaDeterminant Φ d) :
    d Φ.D₀ = 1 := by
  obtain ⟨X, hX⟩ := exists_determinantData_genus_le_deg hC hc Φ Φ.hdeg
  have h := hd Φ.D₀ X.E X.n X.f X.e₀ X.e₀ X.me₀ X.me₀ Φ.hdeg X.hD₀ X.hD₀ hX
  have h0 := determinantComparisonData_base_det_ne_zero hC hc X
  rw [DeterminantComparisonData.dt₀] at h0
  have h1 : (1 - d Φ.D₀) * (Φ.mat (fun i => (X.e₀ i).1) fun j => (X.f j : C.F)).det = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (sub_eq_zero.1 h2).symm
  · exact absurd h2 h0

theorem thetaDeterminant_eq_zero_iff_ell_ne_zero (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {d : C.Dv → Ω} (hd : IsThetaDeterminant Φ d)
    {D : C.Dv} (hdeg : D.deg = (C.g : ℤ) - 1) : d D = 0 ↔ C.ℓ D ≠ 0 := by
  obtain ⟨X, h1, h2⟩ := exists_determinantData_det_eq_mul hC hc Φ hd hdeg
  have h3 := coeffMatrix_det_eq_zero_iff_dim_ne_zero hC hc Φ D (2 • X.E) X.n X.f X.e X.hD
  rw [← h3]
  change d D = 0 ↔ X.dt = 0
  rw [h1, mul_eq_zero, or_iff_left h2]

end Cv

end PadicSections.G.ThetaVarieties
