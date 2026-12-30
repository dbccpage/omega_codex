import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DlogOfEquationDefinedOver : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε →
  ∀ (E₁ : IntermediateField K Ω) (X Y' : C.Dv),
    (E₁ = C'.ptF (k0 K k Ω) P ∨ ∀ a : Ω, a ∈ E₁ ↔ ∃ b ∈ C'.ptF (k0 K k Ω) P, a = b ^ p) →
    X ∈ RationallySpannedDivisors C E₁ → X ∈ B.DegreeZeroDivisors Ω C.F → IsBackwardDifferentialMap k p Δ Δ' P X 0 → Y' ∈ B.DegreeZeroDivisors Ω C.F →
    eX ρ ε Y' - Fintype.card G • Y' ∈ B.Prin Ω C.F →
    ∀ ga : C.F, ga ≠ 0 → B.IsDivOf Ω C.F ga (p • Y' - X) → Δ.dl ga ∈ C.FunctionSubfieldOver E₁

theorem dlog_rational_of_dlogOfEquationDefinedOver (hCd : CurveDerivationStatementB) (hDl : DlogOfEquationDefinedOver) : CurveAutomorphismStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP G _ _ ρ ρ' ε hG hρ hρ' hOd E₁ X Y' hE hX
    hX0 hB hY' hpr heX
  obtain ⟨ga, hga, hdiv⟩ := hpr
  exact hCd p K k Ω hp hU C hC Δ E₁ ga X Y' hdiv hga hX hY'
    (hDl p K k Ω hp hU C hC Δ C' hC' Δ' P hP G ρ ρ' ε hG hρ hρ' hOd E₁ X Y' hE hX hX0 hB hY' heX ga hga hdiv)

end PadicSections.G.Mv
