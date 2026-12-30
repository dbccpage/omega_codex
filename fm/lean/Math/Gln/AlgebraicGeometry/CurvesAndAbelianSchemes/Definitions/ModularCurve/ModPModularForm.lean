import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.PlaceWidth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.QExpansionDifferential
set_option autoImplicit false

noncomputable section
open AlgebraicCurve

namespace ModularCurve

def thetaJ (K : Type*) [Field K] : LaurentSeries K := thetaL K (jExpansionOverField K)

def qExpansionOfWeight (K : Type*) [Field K] (m : ℤ) (G : LaurentSeries K) : LaurentSeries K :=
  G * thetaJ K ^ m

def stackOrd {K : Type*} [Field K] [DecidableEq K] (N : ℕ) [NeZero N] (m : ℤ)
    (G : ↥(modularFunctionFieldC K N)) (x : Place K (modularFunctionFieldC K N)) : ℤ :=
  (placeWidth N x : ℤ) * x.ord G + m * ((jWidth (x.evalAt (jGeomGen K N)) : ℤ) - 1)

def IsModPFormFn (K : Type*) [Field K] (m : ℕ) (G : LaurentSeries K) : Prop :=
  IsIntegral (Algebra.adjoin K ({jExpansionOverField K} : Set (LaurentSeries K)))
      (G ^ 6 * jExpansionOverField K ^ (4 * m) * (jExpansionOverField K - algebraMap K (LaurentSeries K) 1728) ^ (3 * m)) ∧
    IsIntegral (Algebra.adjoin K ({(jExpansionOverField K)⁻¹} : Set (LaurentSeries K)))
      (G ^ 2 * jExpansionOverField K ^ m * (jExpansionOverField K - algebraMap K (LaurentSeries K) 1728) ^ m)

def IsModPCuspFormFn (K : Type*) [Field K] (m : ℕ) (G : LaurentSeries K) : Prop :=
  IsIntegral (Algebra.adjoin K ({jExpansionOverField K} : Set (LaurentSeries K)))
      (G ^ 6 * jExpansionOverField K ^ (4 * m) * (jExpansionOverField K - algebraMap K (LaurentSeries K) 1728) ^ (3 * m)) ∧
    ∃ M : ℕ, IsIntegral (Algebra.adjoin K ({(jExpansionOverField K)⁻¹} : Set (LaurentSeries K)))
      (G ^ (2 * M) * jExpansionOverField K ^ (m * M + 1) * (jExpansionOverField K - algebraMap K (LaurentSeries K) 1728) ^ (m * M))

end ModularCurve

end
