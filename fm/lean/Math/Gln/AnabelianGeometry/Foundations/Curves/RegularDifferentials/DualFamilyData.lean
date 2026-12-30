import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DualFamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TrivialPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv.DiagonalFunctionData

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C : Cv K Ω}

def Dat (L0 : IntermediateField K Ω) (S : Sf T C C) {n : ℕ} (E : Fin n → C.CurvePlace₂) (v : C.F)
    (α : Fin n → C.F) : Prop :=
  Function.Injective E ∧ (∀ i, C.IsRationalPointOver L0 (E i) ∧ E i ≠ C.inf) ∧ n = C.g ∧
    C.ℓ (∑ i, C.pnt (E i)) = 1 ∧
    v ∈ C.FunctionSubfieldOver L0 ∧ v ∈ B.LSp (C.nInf (3 * (C.g : ℤ)) - ∑ i, C.pnt (E i)) ∧
    (∀ i, B.IsUnif (E i) v) ∧
    (∀ i, α i ∈ S.Δ₁.FormsWithBoundedPoles 0 ∧ α i ∈ C.FunctionSubfieldOver L0) ∧
    (∀ i j, C.vl (E j) (α i / S.Δ₁.dr v) = if i = j then 1 else 0)

def IsDualFunctionFamily (L0 : IntermediateField K Ω) {n : ℕ} (E : Fin n → C.CurvePlace₂) (w : Fin n → C.F) : Prop :=
  ∀ j, w j ∈ B.LSp (C.nInf (3 * (C.g : ℤ))) ∧ w j ∈ C.FunctionSubfieldOver L0 ∧ ∀ i, C.vl (E i) (w j) = if i = j then 1 else 0

def Eqn (S : Sf T C C) {n : ℕ} (E : Fin n → C.CurvePlace₂) (v : C.F) (w : Fin n → C.F) (u : Fin n → Ω) : Prop :=
  ∃ φ : C.F, φ ≠ 0 ∧ φ ∈ B.LSp (C.pnt S.P₁ - C.pnt S.P₂ + ∑ i, C.pnt (E i)) ∧
    (v - ∑ j, algebraMap Ω C.F (u j) * w j) / φ ∈
      B.LSp (C.nInf (3 * (C.g : ℤ)) - C.pnt S.P₁ + C.pnt S.P₂ - ∑ i, C.pnt (E i))

def ExistsCommonSpecialization (L0 : IntermediateField K Ω) (S : Sf T C C) : Prop :=
  ∃ (s : Sp Ω) (V : C.CurvePlace₂), s.IsSpecializationOver L0 ∧ PlaceSpecializesTo C L0 s S.P₁ V ∧ PlaceSpecializesTo C L0 s S.P₂ V

end

def ConsW : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (n : ℕ) (E : Fin n → C.CurvePlace₂) (v : C.F) (α : Fin n → C.F), Dat (k0 K k Ω) S E v α →
  ∃ w : Fin n → C.F, IsDualFunctionFamily (k0 K k Ω) E w

def ConsA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (n : ℕ) (E : Fin n → C.CurvePlace₂) (v : C.F) (α : Fin n → C.F), Dat (k0 K k Ω) S E v α →
  ∀ w : Fin n → C.F, IsDualFunctionFamily (k0 K k Ω) E w → ExistsCommonSpecialization (k0 K k Ω) S →
  ∃ u : Fin n → Ω, (∀ i, u i ∈ S.E₀ (k0 K k Ω)) ∧ Eqn S E v w u

def ConsZ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (n : ℕ) (E : Fin n → C.CurvePlace₂) (v : C.F) (α : Fin n → C.F), Dat (k0 K k Ω) S E v α →
  ∀ w : Fin n → C.F, IsDualFunctionFamily (k0 K k Ω) E w → ∀ u : Fin n → Ω, Eqn S E v w u →
  ∀ i (s : Sp Ω) (V : C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V →
      PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V → s.SpecializesTo₂ (u i) 0

def ConsL : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (n : ℕ) (E : Fin n → C.CurvePlace₂) (v : C.F) (α : Fin n → C.F), Dat (k0 K k Ω) S E v α →
  ∀ w : Fin n → C.F, IsDualFunctionFamily (k0 K k Ω) E w → ∀ u : Fin n → Ω, Eqn S E v w u →
  ∀ i (s₁ : Sp Ω), s₁.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) → PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₁ S.P₂ →
      S.IsLeadingCoefficient (k0 K k Ω) s₁ 1 (u i) (α i)

theorem cons_of (hW : ConsW) (hA : ConsA) (hZ : ConsZ) (hL : ConsL) : DiagonalFunctionsFirstOrderTerms := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJac C hC hNH S hΔ hπ hOK hOn hFind n E v α
    hE hEp hn hℓ hv hvL hvu hα hdu
  have hD : Dat (k0 K k Ω) S E v α := ⟨hE, hEp, hn, hℓ, hv, hvL, hvu, hα, hdu⟩
  obtain ⟨w, hw⟩ := hW p K k Ω hp hU h T hT hJac C hC hNH S hΔ hπ hOK hOn hFind n E v α hD
  have hkP : k0 K k Ω ≤ C.ptF (k0 K k Ω) S.P₂ := fun c hc =>
    IntermediateField.subset_adjoin K _ (Or.inl hc)
  by_cases hcc : ExistsCommonSpecialization (k0 K k Ω) S
  · obtain ⟨u, hu, hq⟩ := hA p K k Ω hp hU h T hT hJac C hC hNH S hΔ hπ hOK hOn hFind n E v α hD w hw hcc
    exact ⟨u, hu, hZ p K k Ω hp hU h T hT hJac C hC hNH S hΔ hπ hOK hOn hFind n E v α hD w hw u hq,
      hL p K k Ω hp hU h T hT hJac C hC hNH S hΔ hπ hOK hOn hFind n E v α hD w hw u hq⟩
  · refine ⟨fun _ => 0, fun i => (S.E₀ (k0 K k Ω)).zero_mem, fun i s V hs h1 h2 => ?_, fun i s₁ hs₁ hCt => ?_⟩
    · exact absurd ⟨s, V, hs, h1, h2⟩ hcc
    · exact absurd ⟨s₁, S.P₂, fun c hc => hs₁ c (hkP hc), hCt,
        PadicSections.G.centre_self_of_over_pointField C _ s₁ S.P₂ hs₁⟩ hcc

end PadicSections.G.Mv.DiagonalFunctionData
