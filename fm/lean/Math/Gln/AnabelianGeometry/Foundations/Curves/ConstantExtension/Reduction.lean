import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.JacobianBaseChangeParts

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def ModelStableUnderBaseChange : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → (Cv.curveAlgebraicBaseChange k C).IsCurveModel

def JacobianStableUnderBaseChange : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω,
  C.IsCurveModel → ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
      (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d η i → ∀ Φ' : (Cv.curveAlgebraicBaseChange k C).Frm, Φ'.t = Φ.t → Φ'.lt = Φ.lt → Φ'.D₀ = Φ.D₀ →
      (Cv.curveAlgebraicBaseChange k C).IsJacobianData (k0 k k Ω) (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) Φ' d η i

def LinkPassesToConstantExtension : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω,
  C.IsCurveModel → ∀ (g : ℕ) (Fk : Type) [Field Fk] [Algebra k Fk] (j : Fk →+* C.F) (e : B.HPlace k Fk → C.CurvePlace₂),
    ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 K k Ω) g j e → ZarhinThetaJacobians.CarriesFunctionFieldToCurve (Cv.curveAlgebraicBaseChange k C) (k0 k k Ω) g j e

theorem jacobianConstantExtension_of_parts (h1 : ModelStableUnderBaseChange) (h2 : JacobianStableUnderBaseChange) (h3 : LinkPassesToConstantExtension) : UpJ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C
  refine ⟨fun h => h1 p K k Ω hp hU C h, fun h => ⟨h1 p K k Ω hp hU C h.1, h.2⟩,
    fun h => h2 p K k Ω hp hU C h, fun h => h3 p K k Ω hp hU C h⟩

end PadicSections.G.JacobianBaseChangeParts
