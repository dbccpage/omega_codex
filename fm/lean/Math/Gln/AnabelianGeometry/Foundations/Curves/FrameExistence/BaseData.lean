import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.BaseData

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

def FrameBaseDataExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∃ (M : CurveModelData k Ω (fx k 𝒯.ρ' N)) (T₀ : ThetaVarietyData k Ω) (Φ : M.C.Frm) (dd : M.C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (ζ : ℕ → Ω)
    (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * M.C.g)) (Fin (2 * M.C.g)) ℤ_[l]),
    M.ok ∧ M.C.IsJacobianData (k0 k k Ω) T₀ Φ dd η i ∧ T₀.IsThetaVariety p k M.C.g ∧ ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ ∧ ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ

def FramePowerExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ (M : CurveModelData k Ω (fx k 𝒯.ρ' N)) (T₀ : ThetaVarietyData k Ω) (Φ : M.C.Frm) (dd : M.C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (ζ : ℕ → Ω)
    (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * M.C.g)) (Fin (2 * M.C.g)) ℤ_[l]),
    M.ok → M.C.IsJacobianData (k0 k k Ω) T₀ Φ dd η i → T₀.IsThetaVariety p k M.C.g → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∀ r : ℕ, ∃ (T : ThetaVarietyData k Ω) (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
    T.IsThetaVariety p k ((r + 1) * M.C.g) ∧ T8 T p ((r + 1) * M.C.g) (k0 k k Ω) ∧
      TorsionZeroCountBound T p ((r + 1) * M.C.g) (k0 k k Ω) ∧ Pw k T₀ T ι pr ∧ PwK k T₀ T ι pr ∧
    ∀ c : Fin (r + 1) → ℤ_[l], LinearIndependent ℤ c → Dns k T₀ T ι ι₀ c

def Q {K k : Type} [Field K] [Field k] [Algebra K k] (𝒯 : T2 K k) (p l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω]
    [Algebra k Ω] (N : Subgroup 𝒯.Pg) (M : CurveModelData k Ω (fx k 𝒯.ρ' N)) (T₀ : ThetaVarietyData k Ω)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (r : ℕ) (c : Fin (r + 1) → ℤ_[l]) : Prop :=
  ∀ (T : ThetaVarietyData k Ω) (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
    T.IsThetaVariety p k ((r + 1) * M.C.g) ∧ T8 T p ((r + 1) * M.C.g) (k0 k k Ω) ∧
      TorsionZeroCountBound T p ((r + 1) * M.C.g) (k0 k k Ω) ∧ Pw k T₀ T ι pr ∧ PwK k T₀ T ι pr →
  ∃ (n : ℕ) (Z : IntermediateField k 𝒯.T) (Zm : CurveModelData k Ω Z) (π' : Zm.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
  n ≠ 0 ∧ Z ≤ fx k 𝒯.ρ N ∧ Zm.ok ∧ Mor k Zm.C T π' ∧ I1 k Zm.C T π' ∧
  (∀ g ∈ 𝒯.d.ker, ∃ γ ∈ RationalAutomorphisms k M.C, ∃ γ' ∈ RationalAutomorphisms k Zm.C,
    (∀ x x₁ : fx k 𝒯.ρ' N, (x₁ : 𝒯.T') = 𝒯.ρ' g x → γ (M.j x) = M.j x₁) ∧
    (∀ z : Z, ∃ z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z ∧ γ' (Zm.j z) = Zm.j z₁) ∧
    ∀ (t : Fin (r + 1)) (V V' : Zm.C.CurvePlace₂) (X X₁ : T₀.M),
      pr t (π' V - π' V') = ZarhinThetaJacobians.cl T₀ X →
      (i X₁ : M.C.Dv) = B.HDiv.push (ka γ) (i X : M.C.Dv) →
      pr t (π' (B.HPlace.push (ka γ') V) - π' (B.HPlace.push (ka γ') V')) = ZarhinThetaJacobians.cl T₀ X₁) ∧
  ∀ (hle : Z ≤ fx k 𝒯.ρ N) (v : Fin (2 * M.C.g) → ℚ_[l]) (A : T.M) (D : B.HDiv k Z)
    (X : T₀.M) (D₀ : B.HDiv k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)),
    ZarhinThetaJacobians.cl T A = cv ι ι₀ c v → HasThetaPullbackDatum Zm.C T π' A (Zm.md D) → ZarhinThetaJacobians.cl T₀ X = ι₀ v →
    (i X : M.C.Dv) = M.md D₀ → 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D₀) x →
    pu (IntermediateField.inclusion hle) (QuotientAddGroup.mk D) = n • x

def FrameCoefficientChoice : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ (M : CurveModelData k Ω (fx k 𝒯.ρ' N)) (T₀ : ThetaVarietyData k Ω) (Φ : M.C.Frm) (dd : M.C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (ζ : ℕ → Ω)
    (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * M.C.g)) (Fin (2 * M.C.g)) ℤ_[l]),
    M.ok → M.C.IsJacobianData (k0 k k Ω) T₀ Φ dd η i → T₀.IsThetaVariety p k M.C.g → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∃ (r : ℕ) (c : Fin (r + 1) → ℤ_[l]), c 0 = 1 ∧ LinearIndependent ℤ c ∧ Q 𝒯 p l Ω N M T₀ i ι₀ r c

theorem frameExistence_of_baseData_of_power_of_coefficients (ha : FrameBaseDataExists) (hp : FramePowerExists) (hr : FrameCoefficientChoice) : FrE := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ h1 h2 N hN hNn
  obtain ⟨M, T₀, Φ, dd, η, i, ζ, ι₀, Ψ, a1, a2, a3, a4, a5⟩ := ha p l K k hl hK 𝒯 h𝒯 Ω h1 h2 N hN hNn
  obtain ⟨r, c, c0, cli, hQ⟩ := hr p l K k hl hK 𝒯 h𝒯 Ω h1 h2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
  obtain ⟨T, ι, pr, b1, b2, b3, b4, b5, hD⟩ := hp p l K k hl hK 𝒯 h𝒯 Ω h1 h2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5 r
  obtain ⟨n, Z, Zm, π', q1, q2, q3, q4, q5, q6, q7⟩ := hQ T ι pr ⟨b1, b2, b3, b4, b5⟩
  exact ⟨⟨M, T₀, Φ, dd, η, i, r, T, ι, pr, ζ, ι₀, Ψ, c, n, Z, Zm, π'⟩,
    a1, a2, a3, b1, b2, b3, b4, b5, a4, a5, c0, q1, hD c cli, q2, q3, q4, q5, q6, q7⟩

end PadicSections.G.BaseData
