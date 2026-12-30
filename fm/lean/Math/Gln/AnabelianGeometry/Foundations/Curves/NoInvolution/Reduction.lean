import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.NormalLevelRestriction
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace KernelFixerAndInvolution

def KernelElementFixingMem : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ g ∈ 𝒯.d.ker, (∀ z : 𝓕.Z, 𝒯.ρ g z = z) → g ∈ N

def AntiInvariantAutomorphismExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (hZ : 𝓕.Z ≤ fx k 𝒯.ρ N) (n : ℤ), n ≠ 0 → ∀ c : ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T,
      (∀ V : 𝓕.Zm.C.CurvePlace₂, ∃ V' : 𝓕.Zm.C.CurvePlace₂, n • (𝓕.π' V + 𝓕.π' V') = c) →
    ∃ (m : ℤ) (ω : 𝓕.Z ≃ₐ[k] 𝓕.Z), m ≠ 0 ∧
      (∀ g ∈ 𝒯.d.ker, ∀ z z₁ : 𝓕.Z, (z₁ : 𝒯.T) = 𝒯.ρ g z →
        ((ω z₁ : 𝓕.Z) : 𝒯.T) = 𝒯.ρ g (ω z : 𝓕.Z)) ∧
      ∀ (x' : B.Pic k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)), 𝒯.IsKummerRelated l N x' x →
        ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k 𝓕.Z) l,
          pu (IntermediateField.inclusion hZ) z = m • x ∧ B.Pic.push (kaA ω) z = -z

theorem glue (hNI : NIc) (hfix : KernelElementFixingMem) (hinv : AntiInvariantAutomorphismExists) : CurveModelSecondProperty := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ h1 h2 N hLv hDp 𝓕 h𝓕
  intro n hn c hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hZ, hZm, -, -, hγ, -⟩ := id h𝓕
  obtain ⟨m, ω, hm, hω, hz⟩ := hinv p l K k hlp hfg 𝒯 hOK Ω h1 h2 N hLv hDp 𝓕 h𝓕 hZ n hn c hc
  obtain ⟨χ, hχN, hχo⟩ := hDp.2.2
  have hord : ∃ s : ℕ, orderOf χ = l ^ s := by
    obtain ⟨J', hJ'⟩ := hLv
    obtain ⟨a, ha⟩ := (hOK.2.1.2 J').2.1
    exact FixedFieldRestriction.ord_pow l 𝒯.d 𝒯.ρ' J' a ha (hJ' ▸ hDp.1) χ (fun g hg => hχN g (hJ' ▸ hg))
  refine hNI p l K k hlp hfg 𝒯 hOK N hLv hDp.1 χ hχN hord hχo 𝓕.Z hZ hZm.1 ?_
    (hfix p l K k hlp hfg 𝒯 hOK Ω h1 h2 N hLv hDp 𝓕 h𝓕) ω hω m hm hz
  intro g hg z
  obtain ⟨γ, -, γ', -, -, hs, -⟩ := hγ g hg
  obtain ⟨z₁, hz₁, -⟩ := hs z
  exact ⟨z₁, hz₁⟩

end KernelFixerAndInvolution

end PadicSections.G.Mv
