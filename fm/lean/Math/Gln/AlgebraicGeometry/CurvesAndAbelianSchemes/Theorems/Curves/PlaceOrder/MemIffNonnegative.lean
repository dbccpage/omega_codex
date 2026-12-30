import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Places.MemIffOrderNonneg
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.FrobeniusGeometricSpecialFibre

open AlgebraicCurve
theorem FermatLemmas.Dup.AlgebraicCurve.Place.mem_iff_ord_nonneg {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) {f : F} (hf : f ≠ 0) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_mem_iff_ord_nonneg.solution
#p2m_type_eq_warn FermatLemmas.Dup.AlgebraicCurve.Place.mem_iff_ord_nonneg AlgebraicCurve.Place.mem_iff_ord_nonneg
