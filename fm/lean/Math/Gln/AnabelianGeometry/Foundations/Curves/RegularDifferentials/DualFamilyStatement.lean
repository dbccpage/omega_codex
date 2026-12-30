import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DualDifferentialsAtPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∃ (n : ℕ) (E : Fin n → C.CurvePlace₂) (v : C.F) (α : Fin n → C.F),
    Function.Injective E ∧ (∀ i, C.IsRationalPointOver (k0 K k Ω) (E i) ∧ E i ≠ C.inf) ∧ n = C.g ∧
    C.ℓ (∑ i, C.pnt (E i)) = 1 ∧
    v ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ v ∈ B.LSp (C.nInf (3 * (C.g : ℤ)) - ∑ i, C.pnt (E i)) ∧
    (∀ i, B.IsUnif (E i) v) ∧
    (∀ i, α i ∈ S.Δ₁.FormsWithBoundedPoles 0 ∧ α i ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ i j, C.vl (E j) (α i / S.Δ₁.dr v) = if i = j then 1 else 0) ∧
    ∀ f ∈ S.Δ₁.FormsWithBoundedPoles 0, f ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      ∃ c : Fin n → Ω, (∀ i, c i ∈ k0 K k Ω) ∧ f = ∑ i, algebraMap Ω C.F (c i) * α i

def DiagonalFunctionsFirstOrderTerms : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (n : ℕ) (E : Fin n → C.CurvePlace₂) (v : C.F) (α : Fin n → C.F),
    Function.Injective E → (∀ i, C.IsRationalPointOver (k0 K k Ω) (E i) ∧ E i ≠ C.inf) → n = C.g →
    C.ℓ (∑ i, C.pnt (E i)) = 1 →
    v ∈ C.FunctionSubfieldOver (k0 K k Ω) → v ∈ B.LSp (C.nInf (3 * (C.g : ℤ)) - ∑ i, C.pnt (E i)) →
    (∀ i, B.IsUnif (E i) v) →
    (∀ i, α i ∈ S.Δ₁.FormsWithBoundedPoles 0 ∧ α i ∈ C.FunctionSubfieldOver (k0 K k Ω)) →
    (∀ i j, C.vl (E j) (α i / S.Δ₁.dr v) = if i = j then 1 else 0) →
  ∃ u : Fin n → Ω, (∀ i, u i ∈ S.E₀ (k0 K k Ω)) ∧
    (∀ i (s : Sp Ω) (V : C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V →
      PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V → s.SpecializesTo₂ (u i) 0) ∧
    (∀ i (s₁ : Sp Ω), s₁.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) → PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₁ S.P₂ →
      S.IsLeadingCoefficient (k0 K k Ω) s₁ 1 (u i) (α i))

theorem spanning_differentials_of_dual (hD : DualDifferentialsAtPoints) (hC : DiagonalFunctionsFirstOrderTerms) : SpanningDifferentialsDiagonalFunctions := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJac C hC' hNH S hΔ hπ hOK hOn hFind
  obtain ⟨n, E, v, α, hE, hEp, hn, hℓ, hv, hvL, hvu, hα, hdu, hsp⟩ :=
    hD p K k Ω hp hU h T hT hJac C hC' hNH S hΔ hπ hOK hOn hFind
  obtain ⟨u, hu, hua, hub⟩ :=
    hC p K k Ω hp hU h T hT hJac C hC' hNH S hΔ hπ hOK hOn hFind n E v α hE hEp hn hℓ hv hvL hvu hα hdu
  exact ⟨n, α, u, hα, hu, hua, hub, hsp⟩

end PadicSections.G.Mv
