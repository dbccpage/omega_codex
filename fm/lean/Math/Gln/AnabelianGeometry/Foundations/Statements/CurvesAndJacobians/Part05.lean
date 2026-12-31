import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def Kta : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ a : T.M, ∃ D ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl a), ∃ e : T.M → C.F, Kv C T π a D e ∧
    ∀ b : T.M, T.IsFixedOverSubfield (k0 K k Ω) b → ∃ c : Ω, c ≠ 0 ∧ c • e b ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a)

def Ktb : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv), HasThetaPullbackDatum C T π a D →
    B.HDiv.deg D = 0 ∧ ∀ D' : C.Dv, (HasThetaPullbackDatum C T π a D' ↔ D - D' ∈ B.Prin Ω C.F)

def Ktc : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a a' : T.M) (D D' : C.Dv) (e e' : T.M → C.F) (c c' : C.CurvePlace₂ → T.M → Ωˣ),
    Kvc C T π a D e c → Kvc C T π a' D' e' c' → ∃ e'' : T.M → C.F, Kvc C T π (a + a') (D + D') e'' (c * c')

def Ktd : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π' →
  ∀ (a : T.M) (D D' : C.Dv) (e e' : T.M → C.F) (c c' : C.CurvePlace₂ → T.M → Ωˣ),
    Kvc C T π a D e c → Kvc C T π' a D' e' c' →
    ∃ (e'' : T.M → C.F) (c'' : C.CurvePlace₂ → T.M → Ωˣ), Kvc C T (π + π') a (D + D') e'' c'' ∧
      ∀ (V : C.CurvePlace₂) (y y' : T.M), π V = ZarhinThetaJacobians.cl T y → π' V = ZarhinThetaJacobians.cl T y' → c'' V (y + y') = c V y * c' V y'

def Kte : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv) (e e₁ : T.M → C.F) (c c₁ : C.CurvePlace₂ → T.M → Ωˣ),
    Kvc C T π a D e c → Kvc C T π a D e₁ c₁ →
    ∃ κ : Ωˣ, ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → c₁ V y = κ * c V y

def Ktf : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ a : T.M, (a ∈ T.Λ ∨ ∃ x : ZarhinThetaJacobians.ThetaQuotientGroup T, ∀ V, π V = x) → HasThetaPullbackDatum C T π a 0

def Ktg : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv), HasThetaPullbackDatum C T π a D →
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → HasThetaPullbackDatum C T π (σ • a) (C.gs σ D)) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → HasThetaPullbackDatum C T π (T.red s a) (Finsupp.mapDomain rp D)

def Kth : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (C₁ : Cv K Ω) (j : C.F →ₐ[Ω] C₁.F), C₁.IsCurveModel → j.toRingHom.Finite →
  ∀ (a : T.M) (D : C.Dv) (D₁ : C₁.Dv) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), HasThetaPullbackDatum C T π a D → ZarhinThetaJacobians.IsDivisorPullback₂ j D D₁ →
    (∀ (W : C₁.CurvePlace₂) (V : C.CurvePlace₂), W.1.comap j.toRingHom = V.1 → π₁ W = π V) → HasThetaPullbackDatum C₁ T π₁ a D₁

def Kti : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (h' : ℕ) (T' : ThetaVarietyData K Ω), T'.IsThetaVariety p k h' → ∀ π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T', Mor k C T' π' →
  ∀ (a : T.M) (a' : T'.M) (D D' : C.Dv), HasThetaPullbackDatum C T π a D → HasThetaPullbackDatum C T' π' a' D' →
    HasThetaPullbackDatum C (T.prod T') (fun V => ZarhinThetaJacobians.jInl T T' (π V) + ZarhinThetaJacobians.jInr T T' (π' V))
      (show (T.prod T').M from (a, a')) (D + D')

def Ktj : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d η i →
    (∀ V : C.CurvePlace₂, ∃ y : T.M, π V = ZarhinThetaJacobians.cl T y ∧ (i y : C.Dv) = C.pnt V - C.pnt C.inf) →
    ∀ a : T.M, HasThetaPullbackDatum C T π a (-(i a : C.Dv))

end PadicSections.G.Mv
