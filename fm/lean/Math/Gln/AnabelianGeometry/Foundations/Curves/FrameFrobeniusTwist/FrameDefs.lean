import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.TwistedSubfield

noncomputable section

open Classical

namespace PadicSections.G.TwistFrame₂

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def twistedFrameOfModel {𝒯 : T2 K k} {Ω : Type} [Field Ω] [Algebra k Ω] {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg}
    (p : ℕ) [Fact p.Prime] [CharP k p] (𝓕 : Fr 𝒯 Ω l N) (Zm' : CurveModelData k Ω (subfieldInTwist 𝒯 p 𝓕.Z))
    (J : 𝓕.Zm.C.F →ₐ[Ω] Zm'.C.F) : Fr (𝒯.twL p) Ω l N :=
  ⟨𝓕.M, 𝓕.T₀, 𝓕.Φ, 𝓕.dd, 𝓕.η, 𝓕.i, 𝓕.r, 𝓕.T, 𝓕.ι, 𝓕.pr, 𝓕.ζ, 𝓕.ι₀, 𝓕.Ψ, 𝓕.c, 𝓕.n,
    subfieldInTwist 𝒯 p 𝓕.Z, Zm', 𝓕.π' ∘ und J⟩

def FrameAutomorphismClause {𝒯 : T2 K k} {Ω : Type} [Field Ω] [Algebra k Ω] {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg}
    (𝓕 : Fr 𝒯 Ω l N) : Prop :=
  ∀ g ∈ 𝒯.d.ker, ∃ γ ∈ RationalAutomorphisms k 𝓕.M.C, ∃ γ' ∈ RationalAutomorphisms k 𝓕.Zm.C,
    (∀ x x₁ : fx k 𝒯.ρ' N, (x₁ : 𝒯.T') = 𝒯.ρ' g x → γ (𝓕.M.j x) = 𝓕.M.j x₁) ∧
    (∀ z : 𝓕.Z, ∃ z₁ : 𝓕.Z, (z₁ : 𝒯.T) = 𝒯.ρ g z ∧ γ' (𝓕.Zm.j z) = 𝓕.Zm.j z₁) ∧
    ∀ (t : Fin (𝓕.r + 1)) (V V' : 𝓕.Zm.C.CurvePlace₂) (X X₁ : 𝓕.T₀.M),
      𝓕.pr t (𝓕.π' V - 𝓕.π' V') = ZarhinThetaJacobians.cl 𝓕.T₀ X →
      (𝓕.i X₁ : 𝓕.M.C.Dv) = B.HDiv.push (ka γ) (𝓕.i X : 𝓕.M.C.Dv) →
      𝓕.pr t (𝓕.π' (B.HPlace.push (ka γ') V) - 𝓕.π' (B.HPlace.push (ka γ') V')) = ZarhinThetaJacobians.cl 𝓕.T₀ X₁

def LC {𝒯 : T2 K k} {Ω : Type} [Field Ω] [Algebra k Ω] {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg}
    (𝓕 : Fr 𝒯 Ω l N) : Prop :=
  ∀ (hle : 𝓕.Z ≤ fx k 𝒯.ρ N) (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (A : 𝓕.T.M) (D : B.HDiv k 𝓕.Z)
    (X : 𝓕.T₀.M) (D₀ : B.HDiv k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)),
    ZarhinThetaJacobians.cl 𝓕.T A = cv 𝓕.ι 𝓕.ι₀ 𝓕.c v → HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D) → ZarhinThetaJacobians.cl 𝓕.T₀ X = 𝓕.ι₀ v →
    (𝓕.i X : 𝓕.M.C.Dv) = 𝓕.M.md D₀ → 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D₀) x →
    pu (IntermediateField.inclusion hle) (QuotientAddGroup.mk D) = 𝓕.n • x

theorem frame_ok_iff_clauses {𝒯 : T2 K k} {Ω : Type} [Field Ω] [Algebra k Ω] (p : ℕ) {l : ℕ} [Fact l.Prime]
    {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) : 𝓕.IsValidLevelFrame p ↔
  (𝓕.M.ok ∧ 𝓕.M.C.IsJacobianData (k0 k k Ω) 𝓕.T₀ 𝓕.Φ 𝓕.dd 𝓕.η 𝓕.i ∧ 𝓕.T₀.IsThetaVariety p k 𝓕.M.C.g ∧
  𝓕.T.IsThetaVariety p k ((𝓕.r + 1) * 𝓕.M.C.g) ∧ T8 𝓕.T p ((𝓕.r + 1) * 𝓕.M.C.g) (k0 k k Ω) ∧
  TorsionZeroCountBound 𝓕.T p ((𝓕.r + 1) * 𝓕.M.C.g) (k0 k k Ω) ∧ Pw k 𝓕.T₀ 𝓕.T 𝓕.ι 𝓕.pr ∧ PwK k 𝓕.T₀ 𝓕.T 𝓕.ι 𝓕.pr ∧
  ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l 𝓕.ζ ∧ ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l 𝓕.T₀ 𝓕.ζ 𝓕.ι₀ 𝓕.Ψ ∧ 𝓕.c 0 = 1 ∧ 𝓕.n ≠ 0 ∧ Dns k 𝓕.T₀ 𝓕.T 𝓕.ι 𝓕.ι₀ 𝓕.c ∧
  𝓕.Z ≤ fx k 𝒯.ρ N ∧ 𝓕.Zm.ok ∧ Mor k 𝓕.Zm.C 𝓕.T 𝓕.π' ∧ I1 k 𝓕.Zm.C 𝓕.T 𝓕.π') ∧ FrameAutomorphismClause 𝓕 ∧ LC 𝓕 := by
  unfold Fr.IsValidLevelFrame FrameAutomorphismClause LC; simp only [and_assoc]

end PadicSections.G.TwistFrame₂
