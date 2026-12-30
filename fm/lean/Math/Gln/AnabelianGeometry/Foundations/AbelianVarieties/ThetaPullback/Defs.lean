import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section D

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def NormalizedThetaTranslate (T : ThetaVarietyData K Ω) (m : ℕ) (b X : T.M) : Ω := T.ϑ (m • X + b) / T.χx (m • b) X

variable {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]

variable (k) in
def IsTorsionCoveringFamily (T : ThetaVarietyData K Ω) (m : ℕ) {ι : Type} (c : ι → T.M) : Prop :=
  (∀ i, c i ∈ T.TorsionPreimageSubgroup m ∧ T.IsFixedOverSubfield (k0 K k Ω) (c i)) ∧ ∀ A ∈ T.TorsionPreimageSubgroup m, ∃ i, A - c i ∈ T.Λ

end D

def ThetaSectionsSeparateJacobian : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m → ∀ (ι : Type) [Fintype ι] (c : ι → T.M),
    IsTorsionCoveringFamily k T m c →
    (∀ i, NormalizedThetaTranslate T m (c i) ∈ T.Sec (k0 K k Ω) (m ^ 2) 0) ∧
    (∀ X, ∃ i, NormalizedThetaTranslate T m (c i) X ≠ 0) ∧
    ∀ X Y (a : Ω), (∀ i, NormalizedThetaTranslate T m (c i) Y = a * NormalizedThetaTranslate T m (c i) X) → Y - X ∈ T.Λ

def SectionRatiosReduce : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (n : ℕ) (A : T.M) (ι : Type) (f : ι → T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield (k0 K k Ω) A →
    (∀ i, f i ∈ T.Sec (k0 K k Ω) n A) → (∀ X, ∃ i, f i X ≠ 0) →
    ∀ (s : Sp Ω) (X : T.M) (j : ι), s.IsSpecializationOver (k0 K k Ω) → f j X ≠ 0 → (∀ i, f i X / f j X ∈ s.w) →
      f j (T.red s X) ≠ 0 ∧ ∀ i, s.SpecializesTo₂ (f i X / f j X) (f i (T.red s X) / f j (T.red s X))

def ThetaRatiosStableUpToConstant : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m → ∀ (ι : Type) [Fintype ι] (c : ι → T.M),
    IsTorsionCoveringFamily k T m c → ∀ (σ : Ω ≃ₐ[K] Ω) (j : ι), ∃ κ : ι → Ω, (∀ i, κ i ∈ k0 K k Ω) ∧
    ∀ X, NormalizedThetaTranslate T m (c j) X ≠ 0 → NormalizedThetaTranslate T m (σ • c j) (σ • X) ≠ 0 ∧
      ∀ i, NormalizedThetaTranslate T m (σ • c i) (σ • X) / NormalizedThetaTranslate T m (σ • c j) (σ • X) =
        κ i * σ (NormalizedThetaTranslate T m (c i) X / NormalizedThetaTranslate T m (c j) X)

end PadicSections.G.Mv
