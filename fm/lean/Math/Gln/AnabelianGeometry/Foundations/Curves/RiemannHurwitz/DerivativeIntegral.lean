import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements

namespace PadicSections.G.Mv.DerivativeIntegral

open PadicSections.B PadicSections.O PadicSections.V

theorem deriv_integral_of_integral (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F) :
    PadicSections.Z.DerivIntegralOfIntegralOn k F := by
  intro V t ht h hh
  obtain ⟨-, -, -, -, -, -, hΩ⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨r, t₀, φ, hE, hr⟩ := PadicSections.V.exists_residue_maps k F hF V
  obtain ⟨-, hder⟩ := differential_eq_smul_laurentDerivative hΩ hE hr
  obtain ⟨u, hu, hcoef⟩ := hder h
  obtain ⟨e, he, hev⟩ := exists_differential_uniformizer_eq_unit_smul hE hder ht
  have he0 : e ≠ 0 := fun h0 => by rw [h0, map_zero] at hev; exact zero_ne_one hev
  refine ⟨u / e, ?_, ?_⟩
  · show KaehlerDifferential.D k F h = (u / e) • KaehlerDifferential.D k F t
    rw [hu, he, smul_smul, div_mul_cancel₀ _ he0]
  · have hu1 : V.1.valuation u ≤ 1 := by
      rw [hE.2.2 u]
      intro n hn
      rw [hcoef n]
      rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
      · rw [(hE.2.2 h).1 hh (n + 1) h1, mul_zero]
      · rw [h1]; simp
    rw [map_div₀, hev, div_one]
    exact hu1

end PadicSections.G.Mv.DerivativeIntegral
