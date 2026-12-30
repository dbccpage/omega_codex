import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNet
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.LaurentSeriesDerivative
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

theorem derivationExists_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) :
    PadicSections.G.DerivationExists k F p := by
  intro y Z B0 H
  obtain ⟨hFF, hk, -, -, -, hy, -, hZB, hB0, hB0ne⟩ := H
  haveI := hk
  obtain ⟨V, hV⟩ : ∃ V, B0 V ≠ 0 := by
    by_contra h; push_neg at h; exact hB0ne (Finsupp.ext h)
  have hB1 : B0 V = 1 := le_antisymm (hB0.2 V) (by have := hB0.1 V; simp at this; omega)
  have hZ0 : Z V = 0 := (hZB V).resolve_right hV
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k F hFF).2.1 V
  have hvy : V.1.valuation y = V.1.valuation t ^ (-1 : ℤ) := by
    rw [hy V t ht]; simp [hB1, hZ0]
  have ht0 := Voc_unif_ne_zero V ht
  have hy0 : y ≠ 0 := by
    intro h; rw [h, map_zero] at hvy
    exact (zpow_ne_zero _ ht0) hvy.symm
  have hvs : V.1.valuation y⁻¹ = V.1.valuation t := by
    rw [map_inv₀, hvy, zpow_neg, zpow_one, inv_inv]
  have hs : IsUnif V y⁻¹ := ⟨hvs ▸ ht.1, fun a ha => hvs ▸ ht.2 a ha⟩
  obtain ⟨-, -, hDs, δ0, hδ0, -⟩ := PadicSections.O.DSer_der hFF V y⁻¹ hs
  have h1 : δ0 y⁻¹ = 1 := by
    have e := hδ0 y⁻¹
    have : (δ0 y⁻¹ - 1) • KaehlerDifferential.D k F y⁻¹ = 0 := by
      rw [sub_smul, ← e, one_smul, sub_self]
    have := (smul_eq_zero.1 this).resolve_right hDs
    exact sub_eq_zero.1 this
  have hm : δ0 (y * y⁻¹) = 0 := by rw [mul_inv_cancel₀ hy0]; exact δ0.map_one_eq_zero
  rw [Derivation.leibniz, h1, smul_eq_mul, smul_eq_mul, mul_one] at hm
  have hne : δ0 y ≠ 0 := by
    intro h0; rw [h0, mul_zero, add_zero] at hm; exact hy0 hm
  refine ⟨(δ0 y)⁻¹ • δ0, ?_⟩
  rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne]

end G
end PadicSections
