import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.HomomorphismIdentity

noncomputable section

open Classical

namespace PadicSections.G.MapToPowerStatements

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.HomomorphismIdentity

def R2a : Prop :=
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
  ∃ (n₂ : ℤ) (π : MX.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), n₂ ≠ 0 ∧ Mor k MX.C T π ∧ (∃ V V' : MX.C.CurvePlace₂, π V ≠ π V') ∧
    (∀ (A : T.M) (X' : T₁.M), n₂ • ∑ t, u t (pr t (ZarhinThetaJacobians.cl T A)) = ZarhinThetaJacobians.cl T₁ X' → HasThetaPullbackDatum MX.C T π A (i₁ X' : MX.C.Dv)) ∧
    (∀ g ∈ 𝒯.d.ker, ∀ γ ∈ RationalAutomorphisms k M.C, ∀ γ₁ ∈ RationalAutomorphisms k MX.C,
      (∀ x x₁ : fx k 𝒯.ρ' N, (x₁ : 𝒯.T') = 𝒯.ρ' g x → γ (M.j x) = M.j x₁) →
      (∀ y y₁ : fx k 𝒯.ρ N, (y₁ : 𝒯.T) = 𝒯.ρ g y → γ₁ (MX.j y) = MX.j y₁) →
      ∀ (t : Fin (r + 1)) (V V' : MX.C.CurvePlace₂) (X X₁ : T₀.M), pr t (π V - π V') = ZarhinThetaJacobians.cl T₀ X →
        (i X₁ : M.C.Dv) = B.HDiv.push (ka γ) (i X : M.C.Dv) →
        pr t (π (B.HPlace.push (ka γ₁) V) - π (B.HPlace.push (ka γ₁) V')) = ZarhinThetaJacobians.cl T₀ X₁)

def R2b : Prop :=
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

theorem r2_of_parts (ha : R2a) (hb : R2b) : PadicSections.G.HomomorphismIdentity.R2 := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6 T ι pr hT
  obtain ⟨n₂, π, hπ⟩ := ha p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6 T ι pr hT
  exact hb p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6 T ι pr hT n₂ π hπ

end PadicSections.G.MapToPowerStatements
