import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.ActionCondition
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PicardMap

noncomputable section

open Classical

namespace PadicSections.G.KummerTwistStatements

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.TwistFrame₂ PadicSections.G.FixedFieldEquivRestriction PadicSections.G.DivisorClassMap

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem heZ (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (Z : IntermediateField k 𝒯.T) (c : k) : eZ 𝒯 p Z (algebraMap k Z c) =
      algebraMap k (subfieldInTwist 𝒯 p Z) ((frobeniusEquiv k p).symm c) := by
  apply Subtype.ext
  change (algebraMap k 𝒯.T c) = (algebraMap k 𝒯.T) (frobenius k p ((frobeniusEquiv k p).symm c))
  rw [← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem heL (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg)
    (c : k) : eL 𝒯 p N (algebraMap k _ c) = algebraMap k _ (frobeniusEquiv k p c) := twistLeftEquiv_algebraMap 𝒯 p N c

def PullbackDivisorExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
  ∀ Zm' : CurveModelData k Ω (subfieldInTwist 𝒯 p 𝓕.Z), Zm'.ok → ∀ J : 𝓕.Zm.C.F →ₐ[Ω] Zm'.C.F,
    (J : 𝓕.Zm.C.F →+* Zm'.C.F).comp 𝓕.Zm.j = Zm'.j.comp (aZ 𝒯 p 𝓕.Z : 𝓕.Z →+* subfieldInTwist 𝒯 p 𝓕.Z) →
    CommutesWithGaloisLifts k 𝓕.Zm.C Zm'.C J → IsFrobeniusTwistMap k p 1 𝓕.Zm.C Zm'.C J →
  ∀ (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (A : 𝓕.T.M) (D' : B.HDiv k (subfieldInTwist 𝒯 p 𝓕.Z)),
    ZarhinThetaJacobians.cl 𝓕.T A = cv 𝓕.ι 𝓕.ι₀ 𝓕.c v → HasThetaPullbackDatum Zm'.C 𝓕.T (𝓕.π' ∘ und J) A (Zm'.md D') →
    ∃ D : B.HDiv k 𝓕.Z, HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D)

def FrobRel : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
  ∀ Zm' : CurveModelData k Ω (subfieldInTwist 𝒯 p 𝓕.Z), Zm'.ok → ∀ J : 𝓕.Zm.C.F →ₐ[Ω] Zm'.C.F,
    (J : 𝓕.Zm.C.F →+* Zm'.C.F).comp 𝓕.Zm.j = Zm'.j.comp (aZ 𝒯 p 𝓕.Z : 𝓕.Z →+* subfieldInTwist 𝒯 p 𝓕.Z) →
    CommutesWithGaloisLifts k 𝓕.Zm.C Zm'.C J → IsFrobeniusTwistMap k p 1 𝓕.Zm.C Zm'.C J →
    (∀ (D : B.HDiv k 𝓕.Z) (D₁ : B.HDiv k (subfieldInTwist 𝒯 p 𝓕.Z)), ZarhinThetaJacobians.IsDivisorPullback₂ (aZ 𝒯 p 𝓕.Z) D D₁ →
      ZarhinThetaJacobians.IsDivisorPullback₂ J (Finsupp.mapDomain 𝓕.Zm.e D) (Finsupp.mapDomain Zm'.e D₁)) →
  ∀ (A : 𝓕.T.M) (D : B.HDiv k 𝓕.Z) (D' : B.HDiv k (subfieldInTwist 𝒯 p 𝓕.Z)),
    HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D) → HasThetaPullbackDatum Zm'.C 𝓕.T (𝓕.π' ∘ und J) A (Zm'.md D') →
    (QuotientAddGroup.mk D' : B.Pic k (subfieldInTwist 𝒯 p 𝓕.Z)) =
      p • pm (eZ 𝒯 p 𝓕.Z) (frobeniusEquiv k p).symm (heZ 𝒯 p 𝓕.Z) (QuotientAddGroup.mk D)

def PuT : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k] [Algebra K k] [CharP k p] [PerfectRing k p],
    IsAlgClosed k → ∀ (𝒯 : T2 K k) (N : Subgroup 𝒯.Pg) (Z : IntermediateField k 𝒯.T)
    (hle : Z ≤ fx k 𝒯.ρ N) (hle' : subfieldInTwist 𝒯 p Z ≤ fx k (𝒯.twL p).ρ N),
    B.IsFunField k Z → B.IsFunField k (fx k 𝒯.ρ N) → ∀ D : B.HDiv k Z,
    pu (IntermediateField.inclusion hle')
        (pm (eZ 𝒯 p Z) (frobeniusEquiv k p).symm (heZ 𝒯 p Z) (QuotientAddGroup.mk D)) =
      pm (eL 𝒯 p N).symm (frobeniusEquiv k p).symm (PadicSections.G.DivisorTransportEquiv.he_symm _ _ (heL 𝒯 p N))
        (pu (IntermediateField.inclusion hle) (QuotientAddGroup.mk D))

def KuT : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k] [Algebra K k] [CharP k p] [PerfectRing k p]
    (𝒯 : T2 K k) (N : Subgroup 𝒯.Pg) (χ : N →* kˣ) (x : B.Pic k (fx k (𝒯.twL p).ρ N)),
    IsKummerClass₂ l (𝒯.twL p).ρ N χ x → IsKummerClass₂ l 𝒯.ρ N (χ ^ p) (pm (eL 𝒯 p N) (frobeniusEquiv k p) (heL 𝒯 p N) x)

def KuP : Prop :=
  ∀ (l : ℕ) (K k X G : Type) [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]
    (ρ : G →* RingAut X) (N : Subgroup G) (χ : N →* kˣ) (x : B.Pic k (fx k ρ N)) (m : ℕ),
    IsKummerClass₂ l ρ N χ x → IsKummerClass₂ l ρ N (χ ^ m) (m • x)

end PadicSections.G.KummerTwistStatements
