import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W3

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def HasFiniteSumFibresAwayFromZero (C₁ C₂ : Cv K Ω) (T : ThetaVarietyData K Ω) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∀ y : ZarhinThetaJacobians.ThetaQuotientGroup T, {V : C₁.CurvePlace₂ × C₂.CurvePlace₂ | π₁ V.1 + π₂ V.2 = y}.Finite ∨ y = 0

namespace Sf

variable {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂)

def Rx (L0 : IntermediateField K Ω) (x : S.X) : Subalgebra L0 Ω :=
  Algebra.adjoin L0 {y | ∃ B : Fin 3 → T.M, (∀ i, T.IsFixedOverSubfield L0 (B i)) ∧ ∑ i, B i = 3 • S.b₀ ∧
    y = T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ 3}

def IntegralElementsAt (L0 : IntermediateField K Ω) (x : S.X) : Set Ω := {b | b ∈ S.E L0 x ∧ IsIntegral (S.Rx L0 x) b}

def Up (L0 : IntermediateField K Ω) (x : S.X) (s : Sp Ω) : Prop := s.IsSpecializationOver L0 ∧ T.ϑ (T.red s (S.rep x) + S.b₀) ≠ 0

def IsRegularAtPoint (L0 : IntermediateField K Ω) (x : S.X) (φ : Ω) : Prop :=
  ∀ (s : Sp Ω) (V₁ : C₁.CurvePlace₂) (V₂ : C₂.CurvePlace₂) (τ₁ : C₁.F) (τ₂ : C₂.F), s.IsSpecializationOver L0 →
    T.ϑ (T.red s (S.rep x) + S.b₀) ≠ 0 → PlaceSpecializesTo C₁ L0 s S.P₁ V₁ → PlaceSpecializesTo C₂ L0 s S.P₂ V₂ →
    IsEtaleParameter C₁ L0 V₁ τ₁ → IsEtaleParameter C₂ L0 V₂ τ₂ →
    φ / (C₁.vl S.P₁ (S.Δ₁.dr τ₁) * C₂.vl S.P₂ (S.Δ₂.dr τ₂)) ∈ s.w

def C1 (p : ℕ) (L0 : IntermediateField K Ω) (x : S.X) (φ φ' : Ω) : Prop :=
  ∃ a : ℕ → ℕ → Ω, (∀ i j, a i j ∈ S.E L0 x) ∧
    φ = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, a i j ^ p * S.t₁ ^ i * S.t₂ ^ j ∧
    φ' = a (p - 1) (p - 1)

def om (L0 : IntermediateField K Ω) (x : S.X) : Set Ω := {φ | φ ∈ S.E L0 x ∧ S.IsRegularAtPoint L0 x φ}

def SpecializesIntoBaseField (L0 : IntermediateField K Ω) (x : S.X) (s₀ : Sp Ω) : Prop :=
  S.Up L0 x s₀ ∧ ∀ b ∈ S.IntegralElementsAt L0 x, ∃ c ∈ L0, s₀.SpecializesTo₂ b c

def SpecializationExtends (L0 : IntermediateField K Ω) (x : S.X) (s s₀ : Sp Ω) : Prop :=
  S.Up L0 x s ∧ ∀ b ∈ S.IntegralElementsAt L0 x, ∀ c, s₀.SpecializesTo₂ b c → s.SpecializesTo₂ b c

def IsStableNonzeroSubmodule (p : ℕ) (L0 : IntermediateField K Ω) (x : S.X) (N : Submodule L0 Ω) : Prop :=
  N ≠ ⊥ ∧ (N : Set Ω) ⊆ S.om L0 x ∧ (∀ b ∈ S.IntegralElementsAt L0 x, ∀ φ ∈ N, b * φ ∈ N) ∧
    ∀ φ ∈ N, ∀ φ', S.C1 p L0 x φ φ' → φ' ∈ N

def MemLocalizedSubmodule (L0 : IntermediateField K Ω) (x : S.X) (s₀ : Sp Ω) (N : Submodule L0 Ω) (φ : Ω) : Prop :=
  ∃ b ∈ S.IntegralElementsAt L0 x, s₀.SpecializesTo₂ b 1 ∧ b * φ ∈ N

end Sf

namespace Sf

variable {T : ThetaVarietyData K Ω} {C : Cv K Ω} (S : Sf T C C)

def δ (τ : C.F) : Ω := C.vl S.P₁ τ - C.vl S.P₂ τ

def SpecializesToDiagonalPoint (L0 : IntermediateField K Ω) (x : S.X) (s : Sp Ω) (V : C.CurvePlace₂) (x₀ : T.M) : Prop :=
  s.IsSpecializationOver L0 ∧ PlaceSpecializesTo C L0 s S.P₁ V ∧ PlaceSpecializesTo C L0 s S.P₂ V ∧ T.red s (S.rep x) - x₀ ∈ T.Λ

def Dvx (L0 : IntermediateField K Ω) (x : S.X) (s₁ : Sp Ω) (x₀ : T.M) : Prop :=
  s₁.IsSpecializationOver (C.ptF L0 S.P₂) ∧ S.SpecializesToDiagonalPoint L0 x s₁ S.P₂ x₀

def IsLeadingCoefficient (L0 : IntermediateField K Ω) (s₁ : Sp Ω) (j : ℤ) (φ : Ω) (f : C.F) : Prop :=
  f ∈ C.FunctionSubfieldOver L0 ∧ s₁.SpecializesTo₂ (φ / S.δ S.Δ₁.t₀ ^ j) (C.vl S.P₂ f)

end Sf

end W3

def T6 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  ∀ x : S.X, (S.Rx (k0 K k Ω) x).FG ∧ (S.Rx (k0 K k Ω) x : Set Ω) ⊆ S.E (k0 K k Ω) x ∧
    (∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → (S.Up (k0 K k Ω) x s ↔ ∀ r ∈ S.Rx (k0 K k Ω) x, r ∈ s.w)) ∧
    (∀ s s₀ : Sp Ω, S.Up (k0 K k Ω) x s₀ → S.SpecializationExtends (k0 K k Ω) x s s₀ → T.red s (S.rep x) - T.red s₀ (S.rep x) ∈ T.Λ) ∧
    (∃ e : ℕ, ∀ φ ∈ S.E (k0 K k Ω) x, ∃ r ∈ S.Rx (k0 K k Ω) x, ∃ r' ∈ S.Rx (k0 K k Ω) x, r' ≠ 0 ∧ φ ^ p ^ e * r' = r) ∧
    ∃ t : Finset Ω, S.IntegralElementsAt (k0 K k Ω) x = Submodule.span (S.Rx (k0 K k Ω) x) (t : Set Ω)

def LocalSubmoduleFirstProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  ∀ (x : S.X) (s₀ : Sp Ω) (φ : Ω), S.SpecializesIntoBaseField (k0 K k Ω) x s₀ → φ ∈ S.E (k0 K k Ω) x →
    ((∀ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ → φ ∈ s.w) ↔ ∃ b ∈ S.IntegralElementsAt (k0 K k Ω) x, s₀.SpecializesTo₂ b 1 ∧ b * φ ∈ S.IntegralElementsAt (k0 K k Ω) x)

def Omf : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  ∀ x : S.X, ∃ t : Finset Ω, S.om (k0 K k Ω) x =
    {φ | ∃ b : Ω → Ω, (∀ y ∈ t, b y ∈ S.IntegralElementsAt (k0 K k Ω) x) ∧ φ = ∑ y ∈ t, b y * y}

def C1m : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  ∀ N : Submodule (k0 K k Ω) (S.X → Ω), S.IsSectionModule p (k0 K k Ω) N → ∀ x : S.X,
    ∃ N' : Submodule (k0 K k Ω) Ω, S.IsStableNonzeroSubmodule p (k0 K k Ω) x N' ∧ ∀ φ ∈ N', ∃ γ ∈ N, γ x = φ ∧
      ∀ x' : S.X, (¬ ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) ∧ x'.1 = ZarhinThetaJacobians.cl T (σ • S.rep x)) →
        γ x' = 0

def G0 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  (∀ (x : S.X) (N' : Submodule (k0 K k Ω) Ω) (s₀ : Sp Ω) (φ : Ω), S.IsStableNonzeroSubmodule p (k0 K k Ω) x N' → S.SpecializesIntoBaseField (k0 K k Ω) x s₀ →
    φ ∈ S.om (k0 K k Ω) x → S.MemLocalizedSubmodule (k0 K k Ω) x s₀ N' φ) →
  ∀ N : Submodule (k0 K k Ω) (S.X → Ω), S.IsSectionModule p (k0 K k Ω) N →
    ∀ γ : S.X → Ω, S.IsEquivariantFamily₃ (k0 K k Ω) γ → S.IsRegularSection (k0 K k Ω) γ → γ ∈ N

def C2p : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  ∀ (x : S.X) (N : Submodule (k0 K k Ω) Ω) (s₀ : Sp Ω) (φ : Ω), S.IsStableNonzeroSubmodule p (k0 K k Ω) x N → S.SpecializesIntoBaseField (k0 K k Ω) x s₀ →
    {V : C₁.CurvePlace₂ × C₂.CurvePlace₂ | ∃ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ∧ PlaceSpecializesTo C₁ (k0 K k Ω) s S.P₁ V.1 ∧
      PlaceSpecializesTo C₂ (k0 K k Ω) s S.P₂ V.2}.Finite →
    φ ∈ S.om (k0 K k Ω) x → S.MemLocalizedSubmodule (k0 K k Ω) x s₀ N φ

def D0a : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
    (∀ (s : Sp Ω) (V : C.CurvePlace₂), S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ →
      (∃ s₁ : Sp Ω, S.Dvx (k0 K k Ω) x s₁ x₀) ∧ ∀ V' : C.CurvePlace₂, ∃ s' : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s' V' x₀) ∧
    ∀ (s₁ : Sp Ω) (φ : Ω), S.Dvx (k0 K k Ω) x s₁ x₀ → φ ∈ S.E (k0 K k Ω) x → φ ≠ 0 →
      ∃ (j : ℤ) (f : C.F), f ≠ 0 ∧ S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ f

def D1a : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (V : C.CurvePlace₂) (τ : C.F) (φ : Ω) (j : ℤ) (f : C.F), S.Dvx (k0 K k Ω) x s₁ x₀ → IsEtaleParameter C (k0 K k Ω) V τ →
    φ ∈ S.E (k0 K k Ω) x → (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ ∈ s.w) → 0 ≤ j → S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ f →
    f / S.Δ₁.dr τ ^ j ∈ V.1 ∧
      ∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → s.SpecializesTo₂ (φ / S.δ τ ^ j) (C.vl V (f / S.Δ₁.dr τ ^ j))

def D0b : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (s₀ : Sp Ω), S.SpecializesIntoBaseField (k0 K k Ω) x s₀ →
    {V : C.CurvePlace₂ × C.CurvePlace₂ | ∃ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V.1 ∧
      PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V.2}.Finite ∨
    ∃ x₀ ∈ T.TorsionPreimageSubgroup S.m, ∀ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ↔ ∃ V : C.CurvePlace₂, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀

def LocalSubmoduleSecondProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (φ φ' : Ω) (j : ℤ) (f : C.F), S.Dvx (k0 K k Ω) x s₁ x₀ → φ ∈ S.E (k0 K k Ω) x →
    S.C1 p (k0 K k Ω) x φ φ' → S.IsLeadingCoefficient (k0 K k Ω) s₁ (p * (j + 1) - 1) φ f → S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ' (S.Δ₁.CartierOperator p f)

def D2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ f ∈ S.Δ₁.FormsWithBoundedPoles 0, f ∈ C.FunctionSubfieldOver (k0 K k Ω) → ∃ u ∈ S.E₀ (k0 K k Ω),
    (∀ (s : Sp Ω) (V : C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V → s.SpecializesTo₂ u 0) ∧
    ∀ s₁ : Sp Ω, s₁.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) → PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₁ S.P₂ → S.IsLeadingCoefficient (k0 K k Ω) s₁ 1 u f

def D3 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M) (s₀ s₁ : Sp Ω) (N : Submodule (k0 K k Ω) Ω), x₀ ∈ T.TorsionPreimageSubgroup S.m →
    S.SpecializesIntoBaseField (k0 K k Ω) x s₀ → (∀ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ↔ ∃ V : C.CurvePlace₂, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀) →
    S.Dvx (k0 K k Ω) x s₁ x₀ → S.IsStableNonzeroSubmodule p (k0 K k Ω) x N →
    ∃ n₀ : ℕ, ∀ φ ∈ S.om (k0 K k Ω) x, φ / S.δ S.Δ₁.t₀ ^ n₀ ∈ s₁.w → S.MemLocalizedSubmodule (k0 K k Ω) x s₀ N φ

end PadicSections.G.Mv
