import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.PowerSubfield

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPowerStatements

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistFrame₂ PadicSections.G.FrobeniusPowerFrame

def TwQ : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p → ∀ i : ℕ,
  ∀ Zm' : CurveModelData k Ω (FrobeniusPowerField 𝒯 p i 𝓕.Z), Zm'.ok → ∀ J : Zm'.C.F →ₐ[Ω] 𝓕.Zm.C.F,
    (J : Zm'.C.F →+* 𝓕.Zm.C.F).comp Zm'.j =
      𝓕.Zm.j.comp (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) : FrobeniusPowerField 𝒯 p i 𝓕.Z →+* 𝓕.Z) →
    IsFrobeniusTwistMap k p i Zm'.C 𝓕.Zm.C J

def FrobeniusPowerModelMapExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p → ∀ i : ℕ,
  ∀ Zm' : CurveModelData k Ω (FrobeniusPowerField 𝒯 p i 𝓕.Z), Zm'.ok → ∀ J : Zm'.C.F →ₐ[Ω] 𝓕.Zm.C.F,
    (J : Zm'.C.F →+* 𝓕.Zm.C.F).comp Zm'.j =
      𝓕.Zm.j.comp (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) : FrobeniusPowerField 𝒯 p i 𝓕.Z →+* 𝓕.Z) →
    IsFrobeniusTwistMap k p i Zm'.C 𝓕.Zm.C J →
    ∃ π₂ : Zm'.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T, Mor k Zm'.C 𝓕.T π₂ ∧ ∀ W, π₂ (und J W) = p ^ i • 𝓕.π' W

def I1Q : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω,
    C.IsCurveModel → C₁.IsCurveModel → ∀ (i : ℕ) (j : C.F →ₐ[Ω] C₁.F), IsFrobeniusTwistMap k p i C C₁ j →
    ∀ (T : ThetaVarietyData k Ω) (π : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), I1 k C₁ T π →
    (∀ W, π₂ (und j W) = p ^ i • π W) → I1 k C T π₂

def AcD : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p → ∀ i : ℕ,
  ∀ Zm' : CurveModelData k Ω (FrobeniusPowerField 𝒯 p i 𝓕.Z), Zm'.ok → ∀ J : Zm'.C.F →ₐ[Ω] 𝓕.Zm.C.F,
    (J : Zm'.C.F →+* 𝓕.Zm.C.F).comp Zm'.j =
      𝓕.Zm.j.comp (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) : FrobeniusPowerField 𝒯 p i 𝓕.Z →+* 𝓕.Z) →
    CommutesWithGaloisLifts k Zm'.C 𝓕.Zm.C J → IsFrobeniusTwistMap k p i Zm'.C 𝓕.Zm.C J →
    ∀ π₂ : Zm'.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T, Mor k Zm'.C 𝓕.T π₂ → (∀ W, π₂ (und J W) = p ^ i • 𝓕.π' W) →
    FrameAutomorphismClause (frobeniusPowerFrameOfModel p i 𝓕 Zm' π₂)

def PowerFrameLastClause : Prop :=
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
    ∀ π₂ : Zm'.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T, Mor k Zm'.C 𝓕.T π₂ → (∀ W, π₂ (und J W) = p ^ i • 𝓕.π' W) →
    LC (frobeniusPowerFrameOfModel p i 𝓕 Zm' π₂)

end PadicSections.G.FrobeniusPowerStatements
