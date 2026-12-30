import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.FreenessStatements
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGalois.FA
def TwistedTraceIntegral : Prop := TwistedTraceBasisIndependent → RegularLocalSyzygyFree → ∀ (B : Type) [CommRing B] [IsRegularLocalRing B] (I : Ideal B) [I.IsPrime]
  (f : ℕ) (γB : B ≃+* B), 0 < f → γB ^ f = 1 → (∀ x, γB x - x ∈ I) →
  ∀ (𝕂 : Type) [Field 𝕂] [Algebra (B ⧸ I) 𝕂] [FaithfulSMul (B ⧸ I) 𝕂]
    (j : ℕ) (d : Fin j → B →+ B ⧸ I), (∀ l, IsDer (Ideal.Quotient.mk I) (d l)) →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra B 𝒜] [Module.Finite B 𝒜] (γ : 𝒜 ≃+* 𝒜),
    (∀ x, γ (algebraMap B 𝒜 x) = algebraMap B 𝒜 (γB x)) →
  ∀ (a : Fin j → 𝒜), (∀ k, γ (a k) = a k) → ∀ c : 𝒜,
  ∀ (BI : Type) [CommRing BI] [Algebra B BI] [IsLocalization.AtPrime BI I]
    (AI : Type) [CommRing AI] [Algebra 𝒜 AI] [Algebra BI AI] [Algebra B AI] [IsScalarTower B 𝒜 AI]
    [IsScalarTower B BI AI] [IsLocalization (Algebra.algebraMapSubmonoid 𝒜 I.primeCompl) AI]
    (σ : BI ≃+* BI) (γ' : AI ≃+* AI), (∀ x, σ (algebraMap B BI x) = algebraMap B BI (γB x)) →
    (∀ x, γ' (algebraMap 𝒜 AI x) = algebraMap 𝒜 AI (γ x)) →
    (∀ x, γ' (algebraMap BI AI x) = algebraMap BI AI (σ x)) →
  ∀ (π : BI →+* 𝕂), (∀ x, π (algebraMap B BI x) = algebraMap (B ⧸ I) 𝕂 (Ideal.Quotient.mk I x)) →
  ∀ (d' : Fin j → BI →+ 𝕂), (∀ l, IsDer π (d' l)) →
    (∀ l x, d' l (algebraMap B BI x) = algebraMap (B ⧸ I) 𝕂 (d l x)) →
  ∀ (n : ℕ) (β : Module.Basis (Fin n) BI AI),
    ∃ z : B ⧸ I, Ttr d' (Matrix.of fun i i' => π (β.repr (algebraMap 𝒜 AI c * γ' (β i')) i))
      (fun k => LinearMap.toMatrix β β (LinearMap.mulLeft BI (algebraMap 𝒜 AI (a k)))) =
      algebraMap (B ⧸ I) 𝕂 z

def AbstractTwistedTraceOfIntegral : Prop := EtaleAlgebraLocallyFree → TwistedTraceIntegral → TwistedTraceValue → AbstractTwistedTraceOfSyzygyFree
end ArtinGalois.FA
