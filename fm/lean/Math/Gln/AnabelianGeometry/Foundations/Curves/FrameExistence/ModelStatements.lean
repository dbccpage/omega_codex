import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.MapToPowerStatements

noncomputable section

open Classical

namespace PadicSections.G.ModelStatements

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.HomomorphismIdentity

def GnP : Prop :=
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
  ∀ (T : ThetaVarietyData k Ω) (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
    T.IsThetaVariety p k ((r + 1) * M.C.g) ∧ T8 T p ((r + 1) * M.C.g) (k0 k k Ω) ∧
      TorsionZeroCountBound T p ((r + 1) * M.C.g) (k0 k k Ω) ∧ Pw k T₀ T ι pr ∧ PwK k T₀ T ι pr →
  ∀ (n₂ : ℤ) (π : MX.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), n₂ ≠ 0 ∧ Mor k MX.C T π ∧ (∃ V V' : MX.C.CurvePlace₂, π V ≠ π V') ∧
    (∀ (A : T.M) (X' : T₁.M), n₂ • ∑ t, u t (pr t (ZarhinThetaJacobians.cl T A)) = ZarhinThetaJacobians.cl T₁ X' → HasThetaPullbackDatum MX.C T π A (i₁ X' : MX.C.Dv)) ∧
    (∀ g ∈ 𝒯.d.ker, ∀ γ ∈ RationalAutomorphisms k M.C, ∀ γ₁ ∈ RationalAutomorphisms k MX.C,
      (∀ x x₁ : fx k 𝒯.ρ' N, (x₁ : 𝒯.T') = 𝒯.ρ' g x → γ (M.j x) = M.j x₁) →
      (∀ y y₁ : fx k 𝒯.ρ N, (y₁ : 𝒯.T) = 𝒯.ρ g y → γ₁ (MX.j y) = MX.j y₁) →
      ∀ (t : Fin (r + 1)) (V V' : MX.C.CurvePlace₂) (X X₁ : T₀.M), pr t (π V - π V') = ZarhinThetaJacobians.cl T₀ X →
        (i X₁ : M.C.Dv) = B.HDiv.push (ka γ) (i X : M.C.Dv) →
        pr t (π (B.HPlace.push (ka γ₁) V) - π (B.HPlace.push (ka γ₁) V')) = ZarhinThetaJacobians.cl T₀ X₁) →
  ∀ (C₂ : Cv k Ω) (j : C₂.F →ₐ[Ω] MX.C.F) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (m : ℤ), C₂.IsCurveModelWithThetaCharacteristic → CommutesWithGaloisLifts k C₂ MX.C j →
    Mor k C₂ T π₂ → m ≠ 0 → (∀ V, m • π V = π₂ (und j V)) → 2 ≤ C₂.g

def ZmE : Prop :=
  ∀ (p : ℕ) (K k : Type) [Field K] [Field k] [Algebra K k] (𝒯 : T2 K k) (Ω : Type) [Field Ω] [Algebra k Ω],
    p.Prime → IsUniversalDomain p k k Ω → ∀ (N : Subgroup 𝒯.Pg) (MX : CurveModelData k Ω (fx k 𝒯.ρ N)), MX.ok →
  ∀ (C₂ : Cv k Ω) (j : C₂.F →ₐ[Ω] MX.C.F), C₂.IsCurveModelWithThetaCharacteristic → CommutesWithGaloisLifts k C₂ MX.C j →
  ∃ (Z : IntermediateField k 𝒯.T) (hZ : Z ≤ fx k 𝒯.ρ N) (jZ : Z →+* C₂.F) (eZ : B.HPlace k Z → C₂.CurvePlace₂),
    (⟨C₂, jZ, eZ⟩ : CurveModelData k Ω Z).ok ∧ (∀ z : Z, j (jZ z) = MX.j (IntermediateField.inclusion hZ z)) ∧
    ∀ y : fx k 𝒯.ρ N, (y : 𝒯.T) ∈ Z ↔ MX.j y ∈ (j : C₂.F →+* MX.C.F).range

def AutomorphismRestriction₂ : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (C₂ C' : Cv k Ω) (j : C₂.F →ₐ[Ω] C'.F), C₂.IsCurveModel → C'.IsCurveModel → CommutesWithGaloisLifts k C₂ C' j →
  ∀ γ₁ ∈ RationalAutomorphisms k C', (∀ x : C'.F, γ₁ x ∈ (j : C₂.F →+* C'.F).range ↔ x ∈ (j : C₂.F →+* C'.F).range) →
    ∃ γ' ∈ RationalAutomorphisms k C₂, (∀ f, j (γ' f) = γ₁ (j f)) ∧
      ∀ W : C'.CurvePlace₂, und j (B.HPlace.push (ka γ₁) W) = B.HPlace.push (ka γ') (und j W)

def KernelActionLiftsToModel : Prop :=
  ∀ (p : ℕ) (K k : Type) [Field K] [Field k] [Algebra K k] (Ω : Type) [Field Ω] [Algebra k Ω],
    p.Prime → IsUniversalDomain p k k Ω →
  ∀ {G X : Type} [Group G] [Field X] [Algebra k X] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X)
    (N : Subgroup G), N.Normal → (∀ (g : G) (c : k), ρ g (algebraMap k X c) = algebraMap k X (d g c)) →
  ∀ (M : CurveModelData k Ω (fx k ρ N)), M.ok → ∀ g ∈ d.ker,
    (∀ x : fx k ρ N, ρ g x ∈ fx k ρ N) ∧
    ∃ γ ∈ RationalAutomorphisms k M.C, ∀ x x₁ : fx k ρ N, (x₁ : X) = ρ g x → γ (M.j x) = M.j x₁

def GpE : Prop :=
  ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (p : ℕ), p.Prime → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModel → ∃ P : C.CurvePlace₂, C.IsGenericPointOver (k0 k k Ω) P

end PadicSections.G.ModelStatements
