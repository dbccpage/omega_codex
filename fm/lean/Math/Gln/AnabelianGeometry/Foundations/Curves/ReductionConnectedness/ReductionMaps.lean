import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.FrobeniusRankOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]

def integralGaussSubring (O : ValuationSubring k₁) (z t : L) : Subring L where
  carrier := adjoinIntegralClosure (k₁ := k₁) t ∩ gaussIntegralFunctions O z
  mul_mem' ha hb := ⟨GrdNineCGlue_A_mul _ ha.1 hb.1, fun W hW => W.mul_mem _ _ (ha.2 W hW) (hb.2 W hW)⟩
  one_mem' := ⟨by simpa using GrdNineCGlue_A_alg (k₁ := k₁) t 1, fun W _ => W.one_mem⟩
  add_mem' ha hb := ⟨GrdNineCGlue_A_add _ ha.1 hb.1, fun W hW => W.add_mem _ _ (ha.2 W hW) (hb.2 W hW)⟩
  zero_mem' := ⟨by simpa using GrdNineCGlue_A_alg (k₁ := k₁) t 0, fun W _ => W.zero_mem⟩
  neg_mem' ha := ⟨GrdNineCGlue_A_neg _ ha.1, fun W hW => W.neg_mem _ (ha.2 W hW)⟩

theorem integralGaussSubring_le {O : ValuationSubring k₁} {z t : L} {W : ValuationSubring L}
    (hW : GrdGauss O z W) {b : L} (hb : b ∈ integralGaussSubring O z t) : b ∈ W := hb.2 W hW

def grdNineCPhi (O : ValuationSubring k₁) (z t : L) {W : ValuationSubring L} (hW : GrdGauss O z W)
    {F : Type} [Field F] (r : W →+* F) : integralGaussSubring O z t →+* F :=
  r.comp (Subring.inclusion (S := integralGaussSubring O z t) (T := W.toSubring) (fun _ hb => integralGaussSubring_le hW hb))

theorem grdNineCPhi_apply (O : ValuationSubring k₁) (z t : L) {W : ValuationSubring L}
    (hW : GrdGauss O z W) {F : Type} [Field F] (r : W →+* F) (b : integralGaussSubring O z t) :
    grdNineCPhi O z t hW r b = r ⟨b, integralGaussSubring_le hW b.2⟩ := rfl

theorem gauss_valuation_parameter_eq_one {O : ValuationSubring k₁} {z : L} {W : ValuationSubring L}
    (hW : GrdGauss O z W) : W.valuation z = 1 := by
  have := hW.2 Polynomial.X (fun i => by
    rw [Polynomial.coeff_X]; split_ifs
    · exact O.one_mem
    · exact O.zero_mem) ⟨1, by simp⟩
  simpa using this

theorem gauss_parameter_mem {O : ValuationSubring k₁} {z : L} {W : ValuationSubring L}
    (hW : GrdGauss O z W) : z ∈ W := by
  rw [← W.valuation_le_one_iff, gauss_valuation_parameter_eq_one hW]

theorem gauss_parameter_inv_mem {O : ValuationSubring k₁} {z : L} {W : ValuationSubring L}
    (hW : GrdGauss O z W) : z⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, gauss_valuation_parameter_eq_one hW, inv_one]

end G
end PadicSections
