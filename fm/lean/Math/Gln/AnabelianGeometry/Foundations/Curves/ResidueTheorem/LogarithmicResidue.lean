import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LogarithmicDerivativePower

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem residue_dlog_eq_order (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (hCa : CartierOperatorStatement) (V : C.CurvePlace₂) (τ f : C.F) (hτ : B.IsUnif V τ) (hf : f ≠ 0) (n : ℤ)
    (hn : V.1.valuation f = V.1.valuation τ ^ n) : Δ.rs V (Δ.dl f) = (n : Ω) := by
  have hτ0 := uniformizer_ne_zero₄ hτ
  have hvτ := B.Voc_unif_ne_zero V hτ
  set u := f * (τ ^ n)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hf (inv_ne_zero (zpow_ne_zero _ hτ0))
  have hfu : f = τ ^ n * u := by rw [hu]; field_simp
  have hvu : V.1.valuation u = 1 := by
    rw [hu, map_mul, map_inv₀, map_zpow₀, hn]
    exact mul_inv_cancel₀ (zpow_ne_zero _ hvτ)
  have hv' : V.1.valuation (τ * u) = V.1.valuation τ := by rw [map_mul, hvu, mul_one]
  have hτ' : B.IsUnif V (τ * u) := ⟨by rw [hv']; exact hτ.1, fun a ha => by rw [hv']; exact hτ.2 a ha⟩
  have e1 := residue_logDeriv_uniformizer hp hU hC Δ hCa V (τ * u) hτ'
  have e0 := residue_logDeriv_uniformizer hp hU hC Δ hCa V τ hτ
  rw [coordinateLogDeriv_mul Δ hτ0 hu0] at e1
  have l1 := residue_smul_add hp hU hC Δ V 1 (Δ.dl τ) (Δ.dl u)
  rw [one_smul, one_mul, e1, e0] at l1
  have hru : Δ.rs V (Δ.dl u) = 0 := by
    exact left_eq_add.1 l1
  rw [hfu, coordinateLogDeriv_mul Δ (zpow_ne_zero _ hτ0) hu0, coordinateLogDeriv_zpow Δ hτ0]
  have l2 := residue_smul_add hp hU hC Δ V (n : Ω) (Δ.dl τ) (Δ.dl u)
  rw [Algebra.smul_def, map_intCast] at l2
  rw [l2, e0, hru, mul_one, add_zero]

end

end PadicSections.G.Mv
