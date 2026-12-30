import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.MapToPowerStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.NonconstantMorphism

noncomputable section

open Classical

namespace PadicSections.G.NonTorsionJacobianMap

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.HomomorphismIdentity

def NdU : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ (M : CurveModelData k Ω (fx k 𝒯.ρ' N)) (T₀ : ThetaVarietyData k Ω) (Φ : M.C.Frm) (dd : M.C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (ζ : ℕ → Ω)
    (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * M.C.g)) (Fin (2 * M.C.g)) ℤ_[l]),
    M.ok → M.C.IsJacobianData (k0 k k Ω) T₀ Φ dd η i → T₀.IsThetaVariety p k M.C.g → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∀ (MX : CurveModelData k Ω (fx k 𝒯.ρ N)) (T₁ : ThetaVarietyData k Ω) (Φ₁ : MX.C.Frm) (dd₁ : MX.C.Dv → Ω)
    (η₁ : ↥(B.DegreeZeroDivisors Ω MX.C.F) →+ Additive Ωˣ) (i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω MX.C.F)),
    MX.ok → MX.C.IsJacobianData (k0 k k Ω) T₁ Φ₁ dd₁ η₁ i₁ → T₁.IsThetaVariety p k MX.C.g →
  ∀ φ : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l →+ B.Pic k (fx k 𝒯.ρ N),
    Function.Injective φ → (∀ x' x, 𝒯.IsKummerRelated l N x'.1 x ↔ φ x' = x) →
  ∀ (n₁ : ℤ) (r : ℕ) (c : Fin (r + 1) → ℤ_[l]) (u : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁),
    n₁ ≠ 0 → (∀ t, u t ∈ ZarhinThetaJacobians.Hom k T₀ T₁) → c 0 = 1 → LinearIndependent ℤ c →
    HomomorphismIdentity₂ M T₀ i ι₀ MX T₁ i₁ φ n₁ u c → Eqv 𝒯 N M T₀ i MX T₁ i₁ u →

  ∀ n : ℤ, n ≠ 0 → ∃ v : Fin (2 * M.C.g) → ℚ_[l], n • ∑ t, u t (ι₀ ((c t : ℚ_[l]) • v)) ≠ 0

theorem mapToPower_exists_of_nonTorsionSum (hSw : JacobianGaloisAuxiliaryE) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hKth : Kth) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hSw0 : JacobianGaloisAuxiliaryD) (hKtd : Ktd)
    (hKtb : Ktb) (hKtf : Ktf) (hneg : ThetaPullbackAlongNeg) (hN : NdU) : PadicSections.G.MapToPowerStatements.R2a := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN' hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6 T ι pr hT
  obtain ⟨b1, b2, b3, b4, b5⟩ := hT
  have hNd : ∀ n : ℤ, n ≠ 0 → ∃ A : T.M, n • ∑ t, u t (pr t (ZarhinThetaJacobians.cl T A)) ≠ 0 := by
    intro n hn
    obtain ⟨v, hv⟩ := hN p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN' hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
      MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6 n hn
    obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (cv ι ι₀ c v)
    refine ⟨A, ?_⟩
    have hpr : ∀ t, pr t (ZarhinThetaJacobians.cl T A) = ι₀ ((c t : ℚ_[l]) • v) := by
      intro t
      show pr t ((A : ZarhinThetaJacobians.ThetaQuotientGroup T)) = _
      rw [hA, cv, map_sum]
      simp only [b4.2.1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simpa only [hpr] using hv
  obtain ⟨n₂, π, h1, h2, h3, h4, h5⟩ := PadicSections.G.NonconstantMorphism.core hSw hAu0 hDe hKth hInducedJacobianMapProperty hSw0 hKtd hKtb hKtf hneg
    (Fact.out : p.Prime) hU2 a1.2.1 m1.2.1 a2 a3 m2 m3 u e2 b1 ι pr b4 b5 hNd
  refine ⟨n₂, π, h1, h2, h3, h4, ?_⟩
  intro g hg γ hγ γ₁ hγ₁ hl1 hl2
  exact h5 γ hγ γ₁ hγ₁ (fun t X X₁ Y Y₁ hX hY hu => e6 g hg γ hγ γ₁ hγ₁ hl1 hl2 t X X₁ Y Y₁ hX hY hu)

end PadicSections.G.NonTorsionJacobianMap
