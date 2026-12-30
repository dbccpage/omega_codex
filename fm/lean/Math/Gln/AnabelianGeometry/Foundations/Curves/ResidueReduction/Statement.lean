import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.ReductionDerivationResidue

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def DerivationCommutesWithReduction₃ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ φ : u, ∃ h : Δ.dr φ ∈ u, rd ⟨_, h⟩ = Δ.dr (rd φ)

def ResidueSpecialization : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ (φ : u) (y : C.CurvePlace₂), s.SpecializesTo₂ (∑ᶠ (x : C.CurvePlace₂) (_ : rp x = y), Δ.rs x φ) (Δ.rs y (rd φ))

theorem r2_sk (h1 : DerivationCommutesWithReduction₃) (h2 : ResidueSpecialization) : R2 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ s u rd rp hs hR φ y
  obtain ⟨h, hh⟩ := h1 p K k Ω hp hU C hC Δ s u rd rp hs hR φ
  exact ⟨h, hh, h2 p K k Ω hp hU C hC Δ s u rd rp hs hR φ y⟩

end PadicSections.G.ReductionDerivationResidue
