import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.FrameDefs

noncomputable section

open Classical

namespace PadicSections.G.TwistFrameStatements

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.TwistFrame₂

def I1T : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω,
    C.IsCurveModel → C₁.IsCurveModel → ∀ (i : ℕ) (j : C.F →ₐ[Ω] C₁.F), IsFrobeniusTwistMap k p i C C₁ j →
    ∀ (T : ThetaVarietyData k Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), I1 k C T π → I1 k C₁ T (π ∘ und j)

def AcU : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
  ∀ Zm' : CurveModelData k Ω (subfieldInTwist 𝒯 p 𝓕.Z), Zm'.ok → ∀ J : 𝓕.Zm.C.F →ₐ[Ω] Zm'.C.F,
    (J : 𝓕.Zm.C.F →+* Zm'.C.F).comp 𝓕.Zm.j = Zm'.j.comp (aZ 𝒯 p 𝓕.Z : 𝓕.Z →+* subfieldInTwist 𝒯 p 𝓕.Z) →
    CommutesWithGaloisLifts k 𝓕.Zm.C Zm'.C J → IsFrobeniusTwistMap k p 1 𝓕.Zm.C Zm'.C J →
    FrameAutomorphismClause (twistedFrameOfModel p 𝓕 Zm' J)

def LcU : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
  ∀ Zm' : CurveModelData k Ω (subfieldInTwist 𝒯 p 𝓕.Z), Zm'.ok → ∀ J : 𝓕.Zm.C.F →ₐ[Ω] Zm'.C.F,
    (J : 𝓕.Zm.C.F →+* Zm'.C.F).comp 𝓕.Zm.j = Zm'.j.comp (aZ 𝒯 p 𝓕.Z : 𝓕.Z →+* subfieldInTwist 𝒯 p 𝓕.Z) →
    CommutesWithGaloisLifts k 𝓕.Zm.C Zm'.C J → IsFrobeniusTwistMap k p 1 𝓕.Zm.C Zm'.C J →
    (∀ (D : B.HDiv k 𝓕.Z) (D₁ : B.HDiv k (subfieldInTwist 𝒯 p 𝓕.Z)), ZarhinThetaJacobians.IsDivisorPullback₂ (aZ 𝒯 p 𝓕.Z) D D₁ →
      ZarhinThetaJacobians.IsDivisorPullback₂ J (Finsupp.mapDomain 𝓕.Zm.e D) (Finsupp.mapDomain Zm'.e D₁)) →
    (∀ (D₁ : B.HDiv k (subfieldInTwist 𝒯 p 𝓕.Z)) (D : B.HDiv k 𝓕.Z), ZarhinThetaJacobians.IsDivisorPushforward (aZ 𝒯 p 𝓕.Z) D₁ D →
      ZarhinThetaJacobians.IsDivisorPushforward J (Finsupp.mapDomain Zm'.e D₁) (Finsupp.mapDomain 𝓕.Zm.e D)) →
    LC (twistedFrameOfModel p 𝓕 Zm' J)

end PadicSections.G.TwistFrameStatements
