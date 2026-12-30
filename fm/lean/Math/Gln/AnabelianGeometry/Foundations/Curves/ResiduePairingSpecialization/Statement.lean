import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def AdmissiblePairingsDifferIntegrally : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F), IsPointFieldDegreeZeroDivisor k C P X → IsRationalRepartition k C ξ →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
  ∀ (f f' : C.F) (Df Df' Y Y' : C.Dv), f ≠ 0 → f' ≠ 0 → B.IsDivOf Ω C.F f Df →
    B.IsDivOf Ω C.F f' Df' →
    (∀ x ∈ (X + Df - p • Y).support, rp x ∉ ξ.support) →
    (∀ x ∈ (X + Df' - p • Y').support, rp x ∉ ξ.support) →
    Δ.pr ξ (Δ.dl f) - Δ.pr ξ (Δ.dl f') ∈ s.w

def ExistsMatchedAdele : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F), IsPointFieldDegreeZeroDivisor k C P X → IsRationalRepartition k C ξ →
  ∃ ζ : C'.CurvePlace₂ →₀ C'.F, (∀ U : C'.CurvePlace₂, ζ U ∈ C'.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ U ∈ ζ.support, C'.IsRationalPointOver (k0 K k Ω) U) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
      ∃ (f : C.F) (Df Y : C.Dv), f ≠ 0 ∧ B.IsDivOf Ω C.F f Df ∧
        (∀ x ∈ (X + Df - p • Y).support, rp x ∉ ξ.support) ∧
        Δ.pr ξ (Δ.dl f) - C'.vl P (ζ (rp' P)) ∈ s.w

end PadicSections.G.Mv
