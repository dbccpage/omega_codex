import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TensorFunctionFields

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

structure Sf (T : ThetaVarietyData K Ω) (C₁ C₂ : Cv K Ω) where
  Δ₁ : CoordinateDerivation₂ C₁
  Δ₂ : CoordinateDerivation₂ C₂
  π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T
  π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T
  m : ℕ
  P₁ : C₁.CurvePlace₂
  P₂ : C₂.CurvePlace₂
  b₀ : T.M

def PlaceSpecializesTo (C : Cv K Ω) (L0 : IntermediateField K Ω) (s : Sp Ω) (P V : C.CurvePlace₂) : Prop :=
  ∀ f ∈ C.FunctionSubfieldOver L0, f ∈ V.1 → s.SpecializesTo₂ (C.vl P f) (C.vl V f)

def IsEtaleParameter (C : Cv K Ω) (L0 : IntermediateField K Ω) (V : C.CurvePlace₂) (τ : C.F) : Prop :=
  τ ∈ C.FunctionSubfieldOver L0 ∧ τ ∈ V.1 ∧ B.IsUnif V (τ - algebraMap Ω C.F (C.vl V τ))

namespace Sf

variable {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂)

def X : Type := {x : ZarhinThetaJacobians.ThetaQuotientGroup T // S.m • x = S.π₁ S.P₁ + S.π₂ S.P₂}

def rep (x : S.X) : T.M := Quotient.out x.1

def E₀ (L0 : IntermediateField K Ω) : IntermediateField K Ω := C₁.ptF L0 S.P₁ ⊔ C₂.ptF L0 S.P₂

def E (L0 : IntermediateField K Ω) (x : S.X) : IntermediateField K Ω := S.E₀ L0 ⊔ T.fl (S.rep x)

def t₁ : Ω := C₁.vl S.P₁ S.Δ₁.t₀

def t₂ : Ω := C₂.vl S.P₂ S.Δ₂.t₀

def IsEquivariantFamily₃ (L0 : IntermediateField K Ω) (γ : S.X → Ω) : Prop :=
  (∀ x, γ x ∈ S.E L0 x) ∧ ∀ (σ : Ω ≃ₐ[K] Ω) (x x' : S.X), (∀ a ∈ S.E₀ L0, σ a = a) →
    x'.1 = ZarhinThetaJacobians.cl T (σ • S.rep x) → γ x' = σ (γ x)

def IsRegularSection (L0 : IntermediateField K Ω) (γ : S.X → Ω) : Prop :=
  ∀ (x : S.X) (s : Sp Ω) (V₁ : C₁.CurvePlace₂) (V₂ : C₂.CurvePlace₂) (τ₁ : C₁.F) (τ₂ : C₂.F), s.IsSpecializationOver L0 →
    T.ϑ (T.red s (S.rep x) + S.b₀) ≠ 0 → PlaceSpecializesTo C₁ L0 s S.P₁ V₁ → PlaceSpecializesTo C₂ L0 s S.P₂ V₂ →
    IsEtaleParameter C₁ L0 V₁ τ₁ → IsEtaleParameter C₂ L0 V₂ τ₂ →
    γ x / (C₁.vl S.P₁ (S.Δ₁.dr τ₁) * C₂.vl S.P₂ (S.Δ₂.dr τ₂)) ∈ s.w

def C (p : ℕ) (L0 : IntermediateField K Ω) (γ γ' : S.X → Ω) : Prop :=
  ∀ x, ∃ a : ℕ → ℕ → Ω, (∀ i j, a i j ∈ S.E L0 x) ∧
    γ x = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, a i j ^ p * S.t₁ ^ i * S.t₂ ^ j ∧
    γ' x = a (p - 1) (p - 1)

def Onto (p : ℕ) (L0 : IntermediateField K Ω) (N N' : Submodule L0 (S.X → Ω)) : Prop :=
  (∀ γ ∈ N, ∀ γ', S.C p L0 γ γ' → γ' ∈ N') ∧ ∀ γ' ∈ N', ∃ γ ∈ N, S.C p L0 γ γ'

def IsSectionModule (p : ℕ) (L0 : IntermediateField K Ω) (N : Submodule L0 (S.X → Ω)) : Prop :=
  (∀ γ ∈ N, S.IsEquivariantFamily₃ L0 γ ∧ S.IsRegularSection L0 γ) ∧ S.Onto p L0 N N ∧ (∀ x, ∃ γ ∈ N, γ x ≠ 0) ∧
    ∀ B : Fin 3 → T.M, (∀ i, T.IsFixedOverSubfield L0 (B i)) → ∑ i, B i = 3 • S.b₀ → ∀ γ ∈ N,
      (fun x => T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ 3 * γ x) ∈ N

end Sf

end W

section M

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def Sf.IsAdmissible₂ (p : ℕ) {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) : Prop :=
  C₁.IsCurveModel ∧ C₂.IsCurveModel ∧ Mor k C₁ T S.π₁ ∧ Mor k C₂ T S.π₂ ∧ ¬ p ∣ S.m ∧ G2 C₁ C₂ (k0 K k Ω) S.P₁ S.P₂ ∧
    T.IsFixedOverSubfield (k0 K k Ω) S.b₀ ∧ ∀ x : S.X, T.ϑ (S.rep x + S.b₀) ≠ 0

end M


def CEx : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p →
    (∀ γ : S.X → Ω, S.IsEquivariantFamily₃ (k0 K k Ω) γ → ∃! γ' : S.X → Ω, S.C p (k0 K k Ω) γ γ' ∧ S.IsEquivariantFamily₃ (k0 K k Ω) γ') ∧
    (∀ γ₁ γ₂ γ₁' γ₂' : S.X → Ω, S.C p (k0 K k Ω) γ₁ γ₁' → S.C p (k0 K k Ω) γ₂ γ₂' →
      S.C p (k0 K k Ω) (γ₁ + γ₂) (γ₁' + γ₂')) ∧
    ∀ g γ γ' : S.X → Ω, S.IsEquivariantFamily₃ (k0 K k Ω) g → S.C p (k0 K k Ω) γ γ' →
      S.C p (k0 K k Ω) (fun x => g x ^ p * γ x) (fun x => g x * γ' x)

def CurvePairStatementOne : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (N : Submodule (k0 K k Ω) (S.X → Ω)), S.IsAdmissible₂ k p →
    SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ → HasFiniteMultipleSumFibres C₁ C₂ T S.π₁ S.π₂ → S.IsSectionModule p (k0 K k Ω) N →
    ∀ γ : S.X → Ω, S.IsEquivariantFamily₃ (k0 K k Ω) γ → S.IsRegularSection (k0 K k Ω) γ → γ ∈ N

def Scd : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (S : Sf T C C) (N : Submodule (k0 K k Ω) (S.X → Ω)),
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p →
    SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ → S.IsSectionModule p (k0 K k Ω) N →
    ∀ γ : S.X → Ω, S.IsEquivariantFamily₃ (k0 K k Ω) γ → S.IsRegularSection (k0 K k Ω) γ → γ ∈ N

def CurvePairStatementTwo : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (S : Sf T C C) (N : Submodule (k0 K k Ω) (S.X → Ω)),
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p →
    SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ → S.IsSectionModule p (k0 K k Ω) N → S.m = 1 → T.ϑ S.b₀ ≠ 0 →
    ∀ q ∈ B.LSp (2 • S.Δ₁.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      ∃ γ ∈ N, ∀ (x : S.X) (s : Sp Ω),
        s.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ S.P₂ → s.SpecializesTo₂ (γ x) (C.vl S.P₂ q)

def CurvePairStatementThree : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T8 T p h (k0 K k Ω) →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ c : ℕ, ∀ S : Sf T C₁ C₂, S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ → S.IsAdmissible₂ k p →
    ∃ N : ℕ → Submodule (k0 K k Ω) (S.X → Ω), Monotone N ∧ S.IsSectionModule p (k0 K k Ω) (⨆ n, N n) ∧
      (∀ n ≥ 1, S.Onto p (k0 K k Ω) (N (p * n)) (N n)) ∧ Module.Finite (k0 K k Ω) (N 1) ∧
      (2 ≤ S.m → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
        Module.finrank (k0 K k Ω) (N 1) ≤ Module.finrank Ω (U a D) * (S.m ^ 2 + c) ^ h)

def CurvePairStatementFour : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∃ c j₀ : ℕ, ∀ (S : Sf T C₁ C₂) (j : ℕ) (a : T.M) (D : C₁.Dv × C₂.Dv),
    S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ → S.IsAdmissible₂ k p → S.m = j ^ 2 → j₀ ≤ j →
    T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
    ∃ W : Submodule (k0 K k Ω) (S.X → Ω), Module.Finite (k0 K k Ω) W ∧ (∀ γ ∈ W, S.IsEquivariantFamily₃ (k0 K k Ω) γ ∧ S.IsRegularSection (k0 K k Ω) γ) ∧
      S.Onto p (k0 K k Ω) W W ∧
      Module.finrank Ω (Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) * S.m ^ (2 * h) ≤
        Module.finrank (k0 K k Ω) W + c * S.m ^ (2 * h - 1)

end PadicSections.G.Mv
