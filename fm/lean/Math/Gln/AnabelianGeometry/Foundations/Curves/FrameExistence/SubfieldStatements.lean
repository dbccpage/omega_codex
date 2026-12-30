import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.HomomorphismIdentity

noncomputable section

open Classical

namespace PadicSections.G.SubfieldStatements

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.HomomorphismIdentity

def ZKw : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ (Z : IntermediateField k 𝒯.T) (Z' : IntermediateField k 𝒯.T') (M : CurveModelData k Ω Z') (MX : CurveModelData k Ω Z),
    M.ok → MX.ok →
  ∀ (T₀ : ThetaVarietyData k Ω) (Φ : M.C.Frm) (dd : M.C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)),
    M.C.IsJacobianData (k0 k k Ω) T₀ Φ dd η i → T₀.IsThetaVariety p k M.C.g →
  ∀ (ζ : ℕ → Ω) (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (Ψ : Matrix (Fin (2 * M.C.g)) (Fin (2 * M.C.g)) ℤ_[l]), ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∀ (T₁ : ThetaVarietyData k Ω) (Φ₁ : MX.C.Frm) (dd₁ : MX.C.Dv → Ω)
    (η₁ : ↥(B.DegreeZeroDivisors Ω MX.C.F) →+ Additive Ωˣ) (i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω MX.C.F)),
    MX.C.IsJacobianData (k0 k k Ω) T₁ Φ₁ dd₁ η₁ i₁ → T₁.IsThetaVariety p k MX.C.g →
  ∀ (J' : Finset 𝒯.T') (φ : AddCommGroup.primaryComponent (B.Pic k Z') l →+ B.Pic k Z),
    (∀ (g : 𝒯.Pg) (s : B.ConstantPreservingAut₃ k Z) (s' : B.ConstantPreservingAut₃ k Z'), (∀ y ∈ J', 𝒯.ρ' g y = y) →
      IsRestrictedAction 𝒯.ρ g Z s → IsRestrictedAction 𝒯.ρ' g Z' s' →
      ∀ x y : AddCommGroup.primaryComponent (B.Pic k Z') l, y.1 = B.Pic.push s' x.1 →
        φ y = B.Pic.push s (φ x)) →
  ∃ (n₁ : ℤ) (r : ℕ) (c : Fin (r + 1) → ℤ_[l]) (u : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁),
    n₁ ≠ 0 ∧ (∀ t, u t ∈ ZarhinThetaJacobians.Hom k T₀ T₁) ∧ c 0 = 1 ∧ LinearIndependent ℤ c ∧
    HomomorphismIdentity₂ M T₀ i ι₀ MX T₁ i₁ φ n₁ u c

def EqW : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → l ≠ p →
    IsUniversalDomain p k k Ω →
  ∀ (F F' : Type) [Field F] [Field F'] [Algebra k F] [Algebra k F'] (M : CurveModelData k Ω F) (MX : CurveModelData k Ω F'),
    M.ok → MX.ok →
  ∀ (T₀ : ThetaVarietyData k Ω) (Φ : M.C.Frm) (dd : M.C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)),
    M.C.IsJacobianData (k0 k k Ω) T₀ Φ dd η i → T₀.IsThetaVariety p k M.C.g →
  ∀ (ζ : ℕ → Ω) (ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (Ψ : Matrix (Fin (2 * M.C.g)) (Fin (2 * M.C.g)) ℤ_[l]), ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∀ (T₁ : ThetaVarietyData k Ω) (Φ₁ : MX.C.Frm) (dd₁ : MX.C.Dv → Ω)
    (η₁ : ↥(B.DegreeZeroDivisors Ω MX.C.F) →+ Additive Ωˣ) (i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω MX.C.F)),
    MX.C.IsJacobianData (k0 k k Ω) T₁ Φ₁ dd₁ η₁ i₁ → T₁.IsThetaVariety p k MX.C.g →
  ∀ (φ : AddCommGroup.primaryComponent (B.Pic k F) l →+ B.Pic k F') (n₁ : ℤ) (r : ℕ)
    (c : Fin (r + 1) → ℤ_[l]) (u : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁),
    n₁ ≠ 0 → (∀ t, u t ∈ ZarhinThetaJacobians.Hom k T₀ T₁) → c 0 = 1 → LinearIndependent ℤ c →
    HomomorphismIdentity₂ M T₀ i ι₀ MX T₁ i₁ φ n₁ u c →
  ∀ (s' : B.ConstantPreservingAut₃ k F) (s : B.ConstantPreservingAut₃ k F'),
    (∀ x y : AddCommGroup.primaryComponent (B.Pic k F) l, y.1 = B.Pic.push s' x.1 →
      φ y = B.Pic.push s (φ x)) →
  ∀ γ ∈ RationalAutomorphisms k M.C, ∀ γ₁ ∈ RationalAutomorphisms k MX.C, (∀ x : F, γ (M.j x) = M.j (s'.σ x)) →
    (∀ y : F', γ₁ (MX.j y) = MX.j (s.σ y)) →
  ∀ (t : Fin (r + 1)) (X X₁ : T₀.M) (Y Y₁ : T₁.M),
    (i X₁ : M.C.Dv) = B.HDiv.push (ka γ) (i X : M.C.Dv) →
    (i₁ Y₁ : MX.C.Dv) = B.HDiv.push (ka γ₁) (i₁ Y : MX.C.Dv) →
    u t (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₁ Y → u t (ZarhinThetaJacobians.cl T₀ X₁) = ZarhinThetaJacobians.cl T₁ Y₁

end PadicSections.G.SubfieldStatements
