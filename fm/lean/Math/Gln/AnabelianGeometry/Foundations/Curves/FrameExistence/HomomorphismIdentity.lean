import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.BaseData

noncomputable section

open Classical

namespace PadicSections.G.HomomorphismIdentity

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

section D
variable {K k : Type} [Field K] [Field k] [Algebra K k] {Ω : Type} [Field Ω] [Algebra k Ω] {l : ℕ} [Fact l.Prime]

def HomomorphismIdentity₂ {F F' : Type} [Field F] [Field F'] [Algebra k F] [Algebra k F'] (M : CurveModelData k Ω F) (T₀ : ThetaVarietyData k Ω)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (MX : CurveModelData k Ω F') (T₁ : ThetaVarietyData k Ω) (i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω MX.C.F))
    (φ : AddCommGroup.primaryComponent (B.Pic k F) l →+ B.Pic k F') (n₁ : ℤ) {r : ℕ}
    (u : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁) (c : Fin (r + 1) → ℤ_[l]) : Prop :=
  ∀ (v : Fin (2 * M.C.g) → ℚ_[l]) (x : AddCommGroup.primaryComponent (B.Pic k F) l) (D : B.HDiv k F)
    (D' : B.HDiv k F') (X : T₀.M) (X' : T₁.M),
    x.1 = QuotientAddGroup.mk D → (i X : M.C.Dv) = M.md D → ZarhinThetaJacobians.cl T₀ X = ι₀ v →
    n₁ • φ x = QuotientAddGroup.mk D' → (i₁ X' : MX.C.Dv) = MX.md D' →
    ZarhinThetaJacobians.cl T₁ X' = ∑ t, u t (ι₀ ((c t : ℚ_[l]) • v))

def Eqv (𝒯 : T2 K k) (N : Subgroup 𝒯.Pg) (M : CurveModelData k Ω (fx k 𝒯.ρ' N)) (T₀ : ThetaVarietyData k Ω)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (MX : CurveModelData k Ω (fx k 𝒯.ρ N)) (T₁ : ThetaVarietyData k Ω)
    (i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω MX.C.F)) {r : ℕ} (u : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁) : Prop :=
  ∀ g ∈ 𝒯.d.ker, ∀ γ ∈ RationalAutomorphisms k M.C, ∀ γ₁ ∈ RationalAutomorphisms k MX.C,
    (∀ x x₁ : fx k 𝒯.ρ' N, (x₁ : 𝒯.T') = 𝒯.ρ' g x → γ (M.j x) = M.j x₁) →
    (∀ y y₁ : fx k 𝒯.ρ N, (y₁ : 𝒯.T) = 𝒯.ρ g y → γ₁ (MX.j y) = MX.j y₁) →
    ∀ (t : Fin (r + 1)) (X X₁ : T₀.M) (Y Y₁ : T₁.M),
      (i X₁ : M.C.Dv) = B.HDiv.push (ka γ) (i X : M.C.Dv) →
      (i₁ Y₁ : MX.C.Dv) = B.HDiv.push (ka γ₁) (i₁ Y : MX.C.Dv) →
      u t (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₁ Y → u t (ZarhinThetaJacobians.cl T₀ X₁) = ZarhinThetaJacobians.cl T₁ Y₁

end D

def R1 : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ (M : CurveModelData k Ω (fx k 𝒯.ρ' N)) (T₀ : ThetaVarietyData k Ω) (Φ : M.C.Frm) (dd : M.C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (ζ : ℕ → Ω)
    (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * M.C.g)) (Fin (2 * M.C.g)) ℤ_[l]),
    M.ok → M.C.IsJacobianData (k0 k k Ω) T₀ Φ dd η i → T₀.IsThetaVariety p k M.C.g → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∃ (MX : CurveModelData k Ω (fx k 𝒯.ρ N)) (T₁ : ThetaVarietyData k Ω) (Φ₁ : MX.C.Frm) (dd₁ : MX.C.Dv → Ω)
    (η₁ : ↥(B.DegreeZeroDivisors Ω MX.C.F) →+ Additive Ωˣ) (i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω MX.C.F)),
    MX.ok ∧ MX.C.IsJacobianData (k0 k k Ω) T₁ Φ₁ dd₁ η₁ i₁ ∧ T₁.IsThetaVariety p k MX.C.g ∧
  ∃ φ : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l →+ B.Pic k (fx k 𝒯.ρ N),
    Function.Injective φ ∧ (∀ x' x, 𝒯.IsKummerRelated l N x'.1 x ↔ φ x' = x) ∧
  ∃ (n₁ : ℤ) (r : ℕ) (c : Fin (r + 1) → ℤ_[l]) (u : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁),
    n₁ ≠ 0 ∧ (∀ t, u t ∈ ZarhinThetaJacobians.Hom k T₀ T₁) ∧ c 0 = 1 ∧ LinearIndependent ℤ c ∧
    HomomorphismIdentity₂ M T₀ i ι₀ MX T₁ i₁ φ n₁ u c ∧ Eqv 𝒯 N M T₀ i MX T₁ i₁ u

def R2 : Prop :=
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
    PadicSections.G.BaseData.Q 𝒯 p l Ω N M T₀ i ι₀ r c

theorem pr_of_r1_r2 (h1 : R1) (h2 : R2) : PadicSections.G.BaseData.FrameCoefficientChoice := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
  obtain ⟨MX, T₁, Φ₁, dd₁, η₁, i₁, m1, m2, m3, φ, hφi, hφ, n₁, r, c, u, e1, e2, e3, e4, e5, e6⟩ :=
    h1 p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
  exact ⟨r, c, e3, e4, h2 p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6⟩

end PadicSections.G.HomomorphismIdentity
