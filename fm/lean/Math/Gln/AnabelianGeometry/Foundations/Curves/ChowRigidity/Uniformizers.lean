import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.ReductionStatement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.SpecializationStatement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.RegularLift
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.PrincipalGenerator
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TrivialPoint
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.ValuationUnit

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem rs_mul_eq_zero_of_mem_om_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) {q h : C.F} (hq : q ∈ V.1)
    (hh : h ∈ Δ.FormsWithBoundedPoles 0) : Δ.rs V (q * h) = 0 := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  exact rs_eq_zero_of_div_dr_un_mem Δ (hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC) hC.1 V (q * h)
    (mul_div_dr_un_mem_of_mem_om_zero Δ hC.1 V h q hh hq)

theorem valuation_ne_zero_of_isUnif₆ {K F : Type} [Field K] [Field F] [Algebra K F] (V : B.HPlace K F) {t : F}
    (ht : B.IsUnif V t) : V.1.valuation t ≠ 0 := by
  intro h0
  apply V.2.2
  refine eq_top_iff.2 fun a _ => ?_
  by_contra ha
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have hv : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (by rw [← not_le, V.1.valuation_le_one_iff]; exact ha)
  have := ht.2 _ hv
  rw [h0, le_zero_iff, Valuation.zero_iff] at this
  exact ha0 (inv_eq_zero.1 this)

theorem valuation_unif_zpow_injective {K F : Type} [Field K] [Field F] [Algebra K F] (V : B.HPlace K F) {t : F}
    (ht : B.IsUnif V t) {m n : ℤ} (h : V.1.valuation t ^ m = V.1.valuation t ^ n) : m = n :=
  (zpow_right_inj₀ (zero_lt_iff.2 (valuation_ne_zero_of_isUnif₆ V ht)) (ne_of_lt ht.1)).1 h

end PadicSections.G.Mv
