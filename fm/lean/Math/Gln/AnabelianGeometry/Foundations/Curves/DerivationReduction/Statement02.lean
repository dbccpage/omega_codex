import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DerivationLiftPreservesFunctions : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
  ∀ (E L' : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F), L' ≤ k0 K k Ω → L' ≤ E →
    DerOn E.toSubfield D → (∀ a ∈ E, a ∈ s.w → D a ∈ s.w) → IsDerivationLiftToFunctions C E D δ →
    (∀ f ∈ C.FunctionSubfieldOver L', δ f ∈ C.FunctionSubfieldOver L') → ∀ f ∈ C.FunctionSubfieldOver E, f ∈ u → δ f ∈ u

end PadicSections.G.Mv
