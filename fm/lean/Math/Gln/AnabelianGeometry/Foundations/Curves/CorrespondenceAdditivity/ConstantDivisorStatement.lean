import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.AdelesAdditive

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def RationalDivisorPairsToZero : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F), IsPointFieldDegreeZeroDivisor k C P X → C.fl X ≤ k0 K k Ω → IsRationalRepartition k C ξ →
    ∃ ζ : C'.CurvePlace₂ →₀ C'.F, PhR k p Δ Δ' P X ξ ζ ∧ ∀ η : Δ'.FormsWithBoundedPoles 0, Δ'.pr ζ η = 0

theorem pairingAdjointAdditive_of_rationalDivisorPairsToZero (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hLeR : LocalEquationAuxiliaryC) (hP : SrP) (h1 : PairingIndependentAdmissible)
    (hd2 : RationalDivisorPairsToZero) : PairingAdjointAdditive := by
  have h3 := rationalPairingsSeparateForms_of_cartier hCa
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hPg X X' B B' hX hX' hB hB'
  refine ⟨?_, ?_⟩
  · intro ξ ζ hξ hζ η
    obtain ⟨ζ₁, hζ₁⟩ := hP p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X ξ hX hξ
    obtain ⟨ζ₂, hζ₂⟩ := hP p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X' ξ hX' hξ
    have hs := adeleCorrespondence_add hDe hCa hLeR hp hU hC Δ hC' Δ' P hPg X X' ξ ζ₁ ζ₂ hX hX' hξ hζ₁ hζ₂
    have hadm := hasAdmissibleFunctions_add X X' ξ (hasAdmissibleFunctions_of_gx hLeR hp hU hC P X hX ξ)
      (hasAdmissibleFunctions_of_gx hLeR hp hU hC P X' hX' ξ)
    rw [h1 p K k Ω hp hU C hC Δ C' hC' Δ' P hPg (X + X') ξ ζ (ζ₁ + ζ₂) hadm hξ hζ hs η,
      adelePairing_add_left hp hU hC' Δ', hB ξ ζ₁ hξ hζ₁ η, hB' ξ ζ₂ hξ hζ₂ η]
    simp only [LinearMap.add_apply, Submodule.coe_add]
    rw [adelePairing_add_right hp hU hC Δ]
  · intro hfl
    refine LinearMap.ext fun η => Subtype.ext ?_
    have h0 := h3 p K k Ω hp hU C hC Δ _ (B η).2 (fun ξ hξ => by
      obtain ⟨ζ, hz, hz0⟩ := hd2 p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X ξ hX hfl hξ
      rw [← hB ξ ζ hξ hz η, hz0 η])
    simpa using h0

end PadicSections.G.Mv
