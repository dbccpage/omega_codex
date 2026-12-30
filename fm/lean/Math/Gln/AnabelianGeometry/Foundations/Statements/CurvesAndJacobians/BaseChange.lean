import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section T

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def rsK (K' : IntermediateField K Ω) : (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω) where
  toFun σ := σ.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl

def Bcd (T : ThetaVarietyData K Ω) (K' : IntermediateField K Ω) : ThetaVarietyData K' Ω where
  M := T.M
  ag := T.ag
  act := DistribMulAction.compHom T.M (rsK K')
  Λ := T.Λ
  ϑ := T.ϑ
  c := T.c
  χ := T.χ
  fl := fun X => IntermediateField.adjoin K' (T.fl X : Set Ω)
  red := T.red

end T

def JacobianBaseChange₂ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ K' : IntermediateField K Ω, Algebra.trdeg K K' < Cardinal.aleph0 →
    (Bcd T K').IsThetaVariety p (algebraicClosure K' Ω) h ∧ IsUniversalDomain p K' (algebraicClosure K' Ω) Ω

def MultiplicationByIntegerProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∀ (L : IntermediateField K Ω) (X : T.M), IsAlgClosedFiniteTrdeg L → T.fl (p • X) ≤ L → T.fl X ≤ L) ∧
  ∀ (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (f : T.M → Ω) (m : ℕ), IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A →
    f ∈ T.Sec L n A → 1 ≤ m → (fun X => f (m • X)) ∈ T.Sec L (m ^ 2 * n) (m • A)

def JacobianBaseChangeAuxiliary : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (L : IntermediateField K Ω) (n : ℕ) (A : T.M), IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A →
    Module.finrank L (Submodule.span L (T.Sec L n A)) ≤ n ^ h

def MultiplicationDegreeProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ X : T.M, T.Gen h (k0 K k Ω) X →
    p ^ (2 * h) ≤ IntermediateField.relfinrank (k0 K k Ω ⊔ T.fl (p • X)) (k0 K k Ω ⊔ T.fl X)

def CurveBaseChangeStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (f : T.M → Ω), IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A →
    f ∈ T.Sec L n A → f ≠ 0 → ∀ j : ℕ, ¬ p ∣ j → n + 2 ≤ j ^ 2 →
      ∃ X ∈ T.TorsionPreimageSubgroup (j ^ 2), T.IsFixedOverSubfield (k0 K k Ω) X ∧ f X ≠ 0

section M

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def Mor (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.fl y ≤ C.ptF (k0 K k Ω) V ∧
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → π (C.gp σ V) = ZarhinThetaJacobians.cl T (σ • y)) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → π (rp V) = ZarhinThetaJacobians.cl T (T.red s y)

end M

section V

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def Kvc (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C.Dv) (e : T.M → C.F)
    (c : C.CurvePlace₂ → T.M → Ωˣ) : Prop :=
  ∀ (V : C.CurvePlace₂) (y b : T.M) (τ : C.F), π V = ZarhinThetaJacobians.cl T y → un C V = τ → T.ϑ (y + b) ≠ 0 →
    V.1.valuation (e b) ≤ V.1.valuation τ ^ (-D V) ∧
      C.cf V τ (D V) (e b) = (c V y : Ω) * (T.ϑ (y + a + b) / T.ϑ (y + b))

def Kv (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C.Dv) (e : T.M → C.F) : Prop :=
  ∃ c : C.CurvePlace₂ → T.M → Ωˣ, Kvc C T π a D e c

def HasThetaPullbackDatum (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C.Dv) : Prop :=
  ∃ e : T.M → C.F, Kv C T π a D e

end V

end PadicSections.G.Mv
