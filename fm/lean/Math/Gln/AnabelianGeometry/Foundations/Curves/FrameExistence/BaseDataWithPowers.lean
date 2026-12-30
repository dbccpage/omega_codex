import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.BaseData

noncomputable section

open Classical

namespace PadicSections.G.BaseDataWithPowers

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

def PaP : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∃ (M : CurveModelData k Ω (fx k 𝒯.ρ' N)) (T₀ : ThetaVarietyData k Ω) (Φ : M.C.Frm) (dd : M.C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (ζ : ℕ → Ω)
    (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * M.C.g)) (Fin (2 * M.C.g)) ℤ_[l]),
    M.ok ∧ M.C.IsJacobianData (k0 k k Ω) T₀ Φ dd η i ∧ T₀.IsThetaVariety p k M.C.g ∧ ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ ∧ ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ ∧
    ∀ r : ℕ, ∃ (T : ThetaVarietyData k Ω) (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
      T.IsThetaVariety p k ((r + 1) * M.C.g) ∧ T8 T p ((r + 1) * M.C.g) (k0 k k Ω) ∧
      TorsionZeroCountBound T p ((r + 1) * M.C.g) (k0 k k Ω) ∧ Pw k T₀ T ι pr ∧ PwK k T₀ T ι pr ∧
      ∀ c : Fin (r + 1) → ℤ_[l], LinearIndependent ℤ c → Dns k T₀ T ι ι₀ c

theorem frameExistence_of_baseDataWithPowers (ha : PaP) (hr : PadicSections.G.BaseData.FrameCoefficientChoice) : FrE := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ h1 h2 N hN hNn
  obtain ⟨M, T₀, Φ, dd, η, i, ζ, ι₀, Ψ, a1, a2, a3, a4, a5, hp⟩ := ha p l K k hl hK 𝒯 h𝒯 Ω h1 h2 N hN hNn
  obtain ⟨r, c, c0, cli, hQ⟩ := hr p l K k hl hK 𝒯 h𝒯 Ω h1 h2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
  obtain ⟨T, ι, pr, b1, b2, b3, b4, b5, hD⟩ := hp r
  obtain ⟨n, Z, Zm, π', q1, q2, q3, q4, q5, q6, q7⟩ := hQ T ι pr ⟨b1, b2, b3, b4, b5⟩
  exact ⟨⟨M, T₀, Φ, dd, η, i, r, T, ι, pr, ζ, ι₀, Ψ, c, n, Z, Zm, π'⟩,
    a1, a2, a3, b1, b2, b3, b4, b5, a4, a5, c0, q1, hD c cli, q2, q3, q4, q5, q6, q7⟩

end PadicSections.G.BaseDataWithPowers
