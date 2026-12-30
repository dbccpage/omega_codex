import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def NonHyperellipticGenusPart : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
    3 ≤ C.g

def NonHyperellipticDegreeTwoPart : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
    C.IsCurveModelWithThetaCharacteristic → Jac → ∀ D : C.Dv, D.deg = 2 → C.ℓ D ≤ 1

theorem nonHyperelliptic_of_genus_of_degreeTwo (hA : NonHyperellipticGenusPart) (hB : NonHyperellipticDegreeTwoPart) : NHz := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC Δ π hM hI hN hR hMd hJ
  exact ⟨hA p K k Ω hp hU h T hT C hC Δ π hM hI hN hR, hB p K k Ω hp hU h T hT C hC Δ π hM hI hN hR hMd hJ⟩

end PadicSections.G.Mv
