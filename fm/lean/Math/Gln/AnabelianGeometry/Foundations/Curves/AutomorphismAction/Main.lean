import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.FieldOfDefinition
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

theorem curveAutomorphismProperties_of (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) (hJ8 : J8) : CurveAutomorphismProperties := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ γ hγ
  refine ⟨fun h hh => sh_mem_om_zero hDe2 p k hp hU hC Δ γ h hh, sh_one_eq_self Δ,
    fun γ₂ _ h => sh_mul_eq_sh_sh hDe2 p k hp hU hC Δ γ₂ γ h,
    fun h => cartier_sh_comm hDe2 p k hp hU hC Δ hCa0 γ h,
    fun f => sh_dl_eq_dl_apply hDe2 p k hp hU hC Δ γ f,
    fun V h => rs_push_sh hDe2 p k hp hU hC Δ hCa0 γ V h,
    fun L hL => ⟨mem_FL_iff_apply_mem_FL hγ hL, fun X hX => push_mem_rationallySpannedDivisors hRa hPv hp hU hC hγ hL hX,
      fun V hV => rational_point_push_of_rational_aut hγ hL hV, fun X hX h => fl_push_le_of_fl_le hRa hPv hp hU hC hγ hL hX h⟩,
    fun σ hσ V => gp_place_push_comm hC σ hσ hγ V,
    fun s u rd rp hs hR x => rp_place_push_comm hJ8 hp hU hC hγ hs hR x⟩

theorem curveAutomorphismProperties_holds : CurveAutomorphismProperties :=
  curveAutomorphismProperties_of derivationStatementTwo_holds (cartierOperatorStatement_of_derivation derivationStatementTwo_holds) JacobianConstruction.ra ThetaVarieties.placeDivisorSecondStatement_holds JacobianConstruction.j8

end PadicSections.G.Mv
