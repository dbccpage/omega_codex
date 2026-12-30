import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Rationality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def PdW : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (E₁ : IntermediateField K Ω) (X Y' : C.Dv), k0 K k Ω ≤ E₁ →
    X ∈ RationallySpannedDivisors C E₁ → X ∈ B.DegreeZeroDivisors Ω C.F →
    ∀ ga : C.F, ga ≠ 0 → B.IsDivOf Ω C.F ga (p • Y' - X) →
      ∃ w₀ ∈ C.FunctionSubfieldOver E₁, Δ.dl ga - w₀ ∈ Δ.FormsWithBoundedPoles 0

def FormDefinedOverOfPairings : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (E₁ : IntermediateField K Ω) (T : Finset C.CurvePlace₂), k0 K k Ω ≤ E₁ →
    ∀ w ∈ Δ.FormsWithBoundedPoles 0, (∀ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ → (∀ V ∈ ξ.support, V ∉ T) → Δ.pr ξ w ∈ E₁) →
      w ∈ C.FunctionSubfieldOver E₁

def ResidueMemFieldOfDefinition : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (E₁ : IntermediateField K Ω), k0 K k Ω ≤ E₁ →
    ∀ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ → ∀ w ∈ C.FunctionSubfieldOver E₁, Δ.pr ξ w ∈ E₁

def ResiduePairingAdditiveInForm : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (ξ : C.CurvePlace₂ →₀ C.F) (w w' : C.F), Δ.pr ξ (w - w') = Δ.pr ξ w - Δ.pr ξ w'

def DlogPairingsMemField : Prop :=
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
    ∀ ga : C.F, ga ≠ 0 → B.IsDivOf Ω C.F ga (p • Y' - X) →
    ∃ T : Finset C.CurvePlace₂, ∀ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ → (∀ V ∈ ξ.support, V ∉ T) →
      Δ.pr ξ (Δ.dl ga) ∈ E₁

def BaseConstantsLeField : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C' : Cv K Ω, ∀ P : C'.CurvePlace₂,
  ∀ (E₁ : IntermediateField K Ω),
    (E₁ = C'.ptF (k0 K k Ω) P ∨ ∀ a : Ω, a ∈ E₁ ↔ ∃ b ∈ C'.ptF (k0 K k Ω) P, a = b ^ p) →
    k0 K k Ω ≤ E₁

theorem dlogOfEquationDefinedOver_of_pairings (hW : PdW) (hFk : FormDefinedOverOfPairings) (hR0 : ResidueMemFieldOfDefinition) (hSub : ResiduePairingAdditiveInForm) (hPr : DlogPairingsMemField)
    (hK0 : BaseConstantsLeField) : DlogOfEquationDefinedOver := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP G _ _ ρ ρ' ε hG hρ hρ' hOd E₁ X Y' hE hX
    hX0 hB hY' heX ga hga hdiv
  have hk : k0 K k Ω ≤ E₁ := hK0 p K k Ω hp hU C' P E₁ hE
  obtain ⟨w₀, hw₀, hreg⟩ := hW p K k Ω hp hU C hC Δ E₁ X Y' hk hX hX0 ga hga hdiv
  obtain ⟨T, hT⟩ := hPr p K k Ω hp hU C hC Δ C' hC' Δ' P hP G ρ ρ' ε hG hρ hρ' hOd E₁ X Y' hE hX
    hX0 hB hY' heX ga hga hdiv
  have hw : Δ.dl ga - w₀ ∈ C.FunctionSubfieldOver E₁ := by
    refine hFk p K k Ω hp hU C hC Δ E₁ T hk _ hreg fun ξ hξ hs => ?_
    rw [hSub p K k Ω hp hU C hC Δ ξ]
    exact sub_mem (hT ξ hξ hs) (hR0 p K k Ω hp hU C hC Δ E₁ hk ξ hξ w₀ hw₀)
  have := add_mem hw hw₀
  simpa using this

end PadicSections.G.Mv
