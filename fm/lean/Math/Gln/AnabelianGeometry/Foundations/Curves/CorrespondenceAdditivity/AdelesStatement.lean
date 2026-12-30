import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def PairingAdjointAdditive : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X X' : C.Dv) (B B' : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsPointFieldDegreeZeroDivisor k C P X' → IsBackwardDifferentialMap k p Δ Δ' P X B → IsBackwardDifferentialMap k p Δ Δ' P X' B' →
    IsBackwardDifferentialMap k p Δ Δ' P (X + X') (B + B') ∧ (C.fl X ≤ k0 K k Ω → B = 0)

def AdeleCorrespondenceAdditive : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X X' : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F) (ζ ζ' : C'.CurvePlace₂ →₀ C'.F), IsPointFieldDegreeZeroDivisor k C P X → IsPointFieldDegreeZeroDivisor k C P X' →
    IsRationalRepartition k C ξ → PhR k p Δ Δ' P X ξ ζ → PhR k p Δ Δ' P X' ξ ζ' →
    IsPointFieldDegreeZeroDivisor k C P (X + X') ∧ PhR k p Δ Δ' P (X + X') ξ (ζ + ζ')

def ZeroAdeleForRationalDivisor : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F), IsPointFieldDegreeZeroDivisor k C P X → C.fl X ≤ k0 K k Ω → IsRationalRepartition k C ξ →
    PhR k p Δ Δ' P X ξ 0

theorem pairingAdjointAdditive_of_adeleCorrespondenceAdditive (hP : SrP) (h1 : PairingIndependentOfChoice) (h3 : RationalPairingsSeparateForms) (hd1 : AdeleCorrespondenceAdditive)
    (hd2 : ZeroAdeleForRationalDivisor) : PairingAdjointAdditive := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hPg X X' B B' hX hX' hB hB'
  refine ⟨?_, ?_⟩
  · intro ξ ζ hξ hζ η
    obtain ⟨ζ₁, hζ₁⟩ := hP p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X ξ hX hξ
    obtain ⟨ζ₂, hζ₂⟩ := hP p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X' ξ hX' hξ
    obtain ⟨hXX, hs⟩ := hd1 p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X X' ξ ζ₁ ζ₂ hX hX' hξ hζ₁ hζ₂
    rw [h1 p K k Ω hp hU C hC Δ C' hC' Δ' P hPg (X + X') ξ ζ (ζ₁ + ζ₂) hXX hξ hζ hs η,
      adelePairing_add_left hp hU hC' Δ', hB ξ ζ₁ hξ hζ₁ η, hB' ξ ζ₂ hξ hζ₂ η]
    simp only [LinearMap.add_apply, Submodule.coe_add, mul_add, CoordinateDerivation₂.pr]
    unfold Finsupp.sum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    simp only [residue_add₂ hp hU hC Δ]
  · intro hfl
    refine LinearMap.ext fun η => Subtype.ext ?_
    have h0 := h3 p K k Ω hp hU C hC Δ _ (B η).2 (fun ξ hξ => by
      have hz := hd2 p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X ξ hX hfl hξ
      rw [← hB ξ 0 hξ hz η]
      simp [CoordinateDerivation₂.pr])
    simpa using h0

end PadicSections.G.Mv
