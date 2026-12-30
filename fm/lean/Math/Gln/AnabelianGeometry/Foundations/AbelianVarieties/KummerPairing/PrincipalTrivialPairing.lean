import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def TrivialKummerPairingOfPrincipal : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (m : ℕ) (P : C.CurvePlace₂) (x a : T.M) (D : C.Dv), ¬ p ∣ m → C.IsGenericPointOver (k0 K k Ω) P →
    π P = ZarhinThetaJacobians.cl T (m • x) → a ∈ T.TorsionPreimageSubgroup m → HasThetaPullbackDatum C T π a D →
    D ∈ B.Prin Ω C.F → ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) →
      T.ee m (σ • x - x) a = 1

def PrincipalOfTrivialKummerPairing : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (m : ℕ) (P : C.CurvePlace₂) (x a : T.M) (D : C.Dv), ¬ p ∣ m → C.IsGenericPointOver (k0 K k Ω) P →
    π P = ZarhinThetaJacobians.cl T (m • x) → a ∈ T.TorsionPreimageSubgroup m → HasThetaPullbackDatum C T π a D →
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) → T.ee m (σ • x - x) a = 1) →
      D ∈ B.Prin Ω C.F

theorem curvePairFourthProperty_of_trivialPairing (hF : TrivialKummerPairingOfPrincipal) (hB : PrincipalOfTrivialKummerPairing) : CurvePairFourthProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ m P x a D hm hP hx ha hK
  exact ⟨hF p K k Ω hp hU C hC h T hT π hπ m P x a D hm hP hx ha hK,
    hB p K k Ω hp hU C hC h T hT π hπ m P x a D hm hP hx ha hK⟩

end PadicSections.G.Mv
