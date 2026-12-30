import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.Statements

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusExponentFrame

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistFrame₂ PadicSections.G.FrobeniusPowerFrame

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def frobeniusExponentFrameOfModel {𝒯 : T2 K k} {Ω : Type} [Field Ω] [Algebra k Ω] {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg}
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i e : ℕ) (𝓕 : Fr 𝒯 Ω l N)
    (Zm' : CurveModelData k Ω (FrobeniusPowerField 𝒯 p i 𝓕.Z)) (π₂ : Zm'.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T) : Fr 𝒯 Ω l N :=
  ⟨𝓕.M, 𝓕.T₀, 𝓕.Φ, 𝓕.dd, 𝓕.η, 𝓕.i, 𝓕.r, 𝓕.T, 𝓕.ι, 𝓕.pr, 𝓕.ζ, 𝓕.ι₀, 𝓕.Ψ, 𝓕.c, p ^ e * 𝓕.n,
    FrobeniusPowerField 𝒯 p i 𝓕.Z, Zm', π₂⟩

def FrobeniusPowerModelMapUpToPowExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p → ∀ i : ℕ,
  ∀ Zm' : CurveModelData k Ω (FrobeniusPowerField 𝒯 p i 𝓕.Z), Zm'.ok → ∀ J : Zm'.C.F →ₐ[Ω] 𝓕.Zm.C.F,
    (J : Zm'.C.F →+* 𝓕.Zm.C.F).comp Zm'.j =
      𝓕.Zm.j.comp (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) : FrobeniusPowerField 𝒯 p i 𝓕.Z →+* 𝓕.Z) →
    IsFrobeniusTwistMap k p i Zm'.C 𝓕.Zm.C J →
    ∃ (e : ℕ) (π₂ : Zm'.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T), Mor k Zm'.C 𝓕.T π₂ ∧ ∀ W, π₂ (und J W) = p ^ e • 𝓕.π' W

def PowerFrameMapProperty : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω,
    C.IsCurveModel → C₁.IsCurveModel → ∀ (i : ℕ) (j : C.F →ₐ[Ω] C₁.F), IsFrobeniusTwistMap k p i C C₁ j →
    ∀ (T : ThetaVarietyData k Ω) (π : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (e : ℕ), I1 k C₁ T π →
    (∀ W, π₂ (und j W) = p ^ e • π W) → I1 k C T π₂

def FrobeniusPowerFrameAutomorphismClause : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p → ∀ i : ℕ,
  ∀ Zm' : CurveModelData k Ω (FrobeniusPowerField 𝒯 p i 𝓕.Z), Zm'.ok → ∀ J : Zm'.C.F →ₐ[Ω] 𝓕.Zm.C.F,
    (J : Zm'.C.F →+* 𝓕.Zm.C.F).comp Zm'.j =
      𝓕.Zm.j.comp (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) : FrobeniusPowerField 𝒯 p i 𝓕.Z →+* 𝓕.Z) →
    CommutesWithGaloisLifts k Zm'.C 𝓕.Zm.C J → IsFrobeniusTwistMap k p i Zm'.C 𝓕.Zm.C J →
    ∀ (e : ℕ) (π₂ : Zm'.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T), Mor k Zm'.C 𝓕.T π₂ →
    (∀ W, π₂ (und J W) = p ^ e • 𝓕.π' W) → FrameAutomorphismClause (frobeniusExponentFrameOfModel p i e 𝓕 Zm' π₂)

def FrobeniusPowerFrameLevelClause : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p → ∀ i : ℕ,
  ∀ Zm' : CurveModelData k Ω (FrobeniusPowerField 𝒯 p i 𝓕.Z), Zm'.ok → ∀ J : Zm'.C.F →ₐ[Ω] 𝓕.Zm.C.F,
    (J : Zm'.C.F →+* 𝓕.Zm.C.F).comp Zm'.j =
      𝓕.Zm.j.comp (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) : FrobeniusPowerField 𝒯 p i 𝓕.Z →+* 𝓕.Z) →
    CommutesWithGaloisLifts k Zm'.C 𝓕.Zm.C J → IsFrobeniusTwistMap k p i Zm'.C 𝓕.Zm.C J →
    (∀ (D : B.HDiv k (FrobeniusPowerField 𝒯 p i 𝓕.Z)) (D₁ : B.HDiv k 𝓕.Z),
      ZarhinThetaJacobians.IsDivisorPullback₂ (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z)) D D₁ →
      ZarhinThetaJacobians.IsDivisorPullback₂ J (Finsupp.mapDomain Zm'.e D) (Finsupp.mapDomain 𝓕.Zm.e D₁)) →
    ∀ (e : ℕ) (π₂ : Zm'.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T), Mor k Zm'.C 𝓕.T π₂ →
    (∀ W, π₂ (und J W) = p ^ e • 𝓕.π' W) → LC (frobeniusExponentFrameOfModel p i e 𝓕 Zm' π₂)

end PadicSections.G.FrobeniusExponentFrame
