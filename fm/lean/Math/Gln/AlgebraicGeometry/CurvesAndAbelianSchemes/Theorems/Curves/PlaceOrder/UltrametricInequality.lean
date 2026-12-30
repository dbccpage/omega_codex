import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicCurve_Place_min_ord_le_ord_add

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Place.ord"
namespace PlaceOrderAddition
p2m_open "AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem le_ord_add (v : Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (v.ord f) (v.ord g) ≤ v.ord (f + g) := by
  have hf' := v.adicValuation_ne_zero hf
  have hg' := v.adicValuation_ne_zero hg
  have hfg' := v.adicValuation_ne_zero hfg
  have hmax : v.adicValuation (f + g) ≤ max (v.adicValuation f) (v.adicValuation g) :=
    Valuation.map_add _ _ _
  unfold Place.ord
  rcases le_max_iff.mp hmax with hle | hle
  · have := (WithZero.log_le_log hfg' hf').mpr hle
    omega
  · have := (WithZero.log_le_log hfg' hg').mpr hle
    omega

end AlgebraicCurve.PlaceOrderAddition

theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] (v : AlgebraicCurve.Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (v.ord f) (v.ord g) ≤ v.ord (f + g) :=
  AlgebraicCurve.PlaceOrderAddition.le_ord_add v hf hg hfg
end S_AlgebraicCurve_Place_min_ord_le_ord_add
end FermatProofs
end
section

theorem AlgebraicCurve.Place.min_ord_le_ord_add {K F : Type*} [Field K] [Field F] [Algebra K F] (v : AlgebraicCurve.Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (v.ord f) (v.ord g) ≤ v.ord (f + g) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_min_ord_le_ord_add.solution
end
