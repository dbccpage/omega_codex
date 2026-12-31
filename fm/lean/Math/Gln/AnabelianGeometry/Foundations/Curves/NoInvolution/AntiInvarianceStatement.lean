import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.NegatingAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.AntiInvarianceDescent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace AntiInvariantClasses

def KummerDivisorAntiInvariance : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ (h : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ γ ∈ RationalAutomorphisms k C, ∀ (N : ℕ) (c : ZarhinThetaJacobians.ThetaQuotientGroup T), N ≠ 0 →
    (∀ V : C.CurvePlace₂, N • (π V + π (B.HPlace.push (ka γ) V)) = c) →
  ∀ (A : T.M) (D : C.Dv), HasThetaPullbackDatum C T π (N • A) D → B.HDiv.push (ka γ) D + D ∈ B.Prin Ω C.F

def FNγ : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (n : ℤ), n ≠ 0 → ∀ c : ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T,
      (∀ V : 𝓕.Zm.C.CurvePlace₂, ∃ V' : 𝓕.Zm.C.CurvePlace₂, n • (𝓕.π' V + 𝓕.π' V') = c) →
    ∃ γ ∈ RationalAutomorphisms k 𝓕.Zm.C, ∃ c' : ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T,
      (∀ V : 𝓕.Zm.C.CurvePlace₂, n.natAbs • (𝓕.π' V + 𝓕.π' (B.HPlace.push (ka γ) V)) = c') ∧
      ∀ g ∈ 𝒯.d.ker, ∀ z z₁ w w₁ : 𝓕.Z, (z₁ : 𝒯.T) = 𝒯.ρ g z → 𝓕.Zm.j w = γ (𝓕.Zm.j z) →
        𝓕.Zm.j w₁ = γ (𝓕.Zm.j z₁) → (w₁ : 𝒯.T) = 𝒯.ρ g w

theorem anti_invariant_automorphism_of_parts (hB2 : B2) (hKtc : Ktc) (hKtf : Ktf) (hAn : KummerDivisorAntiInvariance) (hγ : FNγ) : AntiInvariantAutomorphism.FNw := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ h1 h2 N hLv hDp 𝓕 h𝓕 n hn c hc
  have hp : p.Prime := Fact.out
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, hZm, hMor, -⟩ := id h𝓕
  obtain ⟨γ, hγA, c', hprop, hcomm⟩ := hγ p l K k hlp hfg 𝒯 hOK Ω h1 h2 N hLv hDp 𝓕 h𝓕 n hn c hc
  obtain ⟨ω, hω⟩ := AntiInvariantDescent.desc 𝓕.Zm hZm γ hγA
  refine ⟨ω, ?_, ?_⟩
  · intro g hg z z₁ hz
    exact hcomm g hg z z₁ (ω z) (ω z₁) hz (hω z) (hω z₁)
  · intro A D hK
    have hN : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
    have hK' := PullbackClassDivisibility.kcN hKtc hKtf hp h2 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor hK n.natAbs
    have hP := hAn p k Ω hp h2 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor γ hγA n.natAbs c' hN hprop A _ hK'
    have e : n.natAbs • 𝓕.Zm.md D = 𝓕.Zm.md (n.natAbs • D) :=
      ((Finsupp.mapDomain.addMonoidHom 𝓕.Zm.e).map_nsmul n.natAbs D).symm
    rw [e] at hP
    have hA := AntiInvariantDescent.anti_desc hB2 hp h2 𝓕.Zm hZm γ ω hω _ hP
    rw [QuotientAddGroup.mk_nsmul, map_nsmul] at hA
    rcases Int.natAbs_eq n with hn' | hn'
    · rw [hn', natCast_zsmul, map_nsmul, hA]
    · rw [hn', neg_smul, natCast_zsmul, map_neg, map_nsmul, hA, neg_neg]

end AntiInvariantClasses

end PadicSections.G.Mv
