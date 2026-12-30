import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.Equivariance

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def UniversalDomainFiniteExtension : Prop :=
  ∀ (p : ℕ) (K K₂ k Ω : Type) [Field K] [Field K₂] [Field k] [Field Ω] [Algebra K K₂] [Algebra K k]
    [Algebra K Ω] [Algebra K₂ k] [Algebra K₂ Ω] [Algebra k Ω] [IsScalarTower K K₂ k]
    [IsScalarTower K₂ k Ω] [IsScalarTower K k Ω] [IsScalarTower K K₂ Ω],
    IsUniversalDomain p K k Ω → FiniteDimensional K K₂ → IsUniversalDomain p K₂ k Ω

def FiniteExtensionFG : Prop :=
  ∀ (K K₂ : Type) [Field K] [Field K₂] [Algebra K K₂], FiniteDimensional K K₂ →
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∃ s : Finset K₂, Subfield.closure (s : Set K₂) = ⊤

def AutRestrictsToConstants : Prop :=
  ∀ (p : ℕ) (K₂ k Ω : Type) [Field K₂] [Field k] [Field Ω] [Algebra K₂ k] [Algebra K₂ Ω] [Algebra k Ω]
    [IsScalarTower K₂ k Ω], IsUniversalDomain p K₂ k Ω → ∀ σ : Ω ≃ₐ[K₂] Ω,
    ∃ d : k ≃ₐ[K₂] k, ∀ c : k, algebraMap k Ω (d c) = σ (algebraMap k Ω c)

def PicPrimaryEqJacobianPrimary : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] (K K₂ k Ω : Type) [Field K] [Field K₂] [Field k]
    [Field Ω] [Algebra K K₂] [Algebra K k] [Algebra K Ω] [Algebra K₂ k] [Algebra K₂ Ω]
    [Algebra k Ω] [IsScalarTower K K₂ k] [IsScalarTower K₂ k Ω] [IsScalarTower K k Ω]
    [IsScalarTower K K₂ Ω], p.Prime → IsUniversalDomain p K₂ k Ω → l ≠ p →
    ∀ (F : Type) [Field F] [Algebra k F] (F₀ : Subfield F) (g : ℕ), IsFunField k F →
      Kf (k := k) K F₀ →
    ∀ (C : Cv K₂ Ω) (j : F →+* C.F) (e : HPlace k F → C.CurvePlace₂), C.IsCurveModelWithThetaCharacteristic →
      C.F₀ = Subfield.closure (Set.range (fun c : K₂ => algebraMap Ω C.F (algebraMap K₂ Ω c)) ∪
        j '' (F₀ : Set F)) → CarriesFunctionFieldToCurve C (k0 K₂ k Ω) g j e →
    ∀ (T : ThetaVarietyData K₂ Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
      (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K₂ k Ω) T Φ d η iJ → T.IsThetaVariety p k C.g →
    (∀ D : HDiv k F, HDiv.deg (Finsupp.mapDomain e D : C.Dv) = HDiv.deg D) ∧
    ∃ τ : AddCommGroup.primaryComponent (Pic k F) l ≃+ AddCommGroup.primaryComponent (ThetaQuotientGroup T) l,
      (∀ (x : AddCommGroup.primaryComponent (Pic k F) l) (D : HDiv k F), x.1 = QuotientAddGroup.mk D →
        ∃ X : T.M, (iJ X : C.Dv) = Finsupp.mapDomain e D ∧ ((τ x : ThetaQuotientGroup T)) = cl T X) ∧
      (∀ (x : AddCommGroup.primaryComponent (Pic k F) l) (D : HDiv k F) (X : T.M),
        (iJ X : C.Dv) = Finsupp.mapDomain e D → ((τ x : ThetaQuotientGroup T)) = cl T X → x.1 = QuotientAddGroup.mk D) ∧
      ∀ (σ : Ω ≃ₐ[K₂] Ω) (dk : k ≃ₐ[K] k), (∀ c : k, algebraMap k Ω (dk c) = σ (algebraMap k Ω c)) →
        ∀ s : ConstantPreservingAut₃ k F, FixesSubfieldActsOnConstants F₀ dk s → ∀ (x y : AddCommGroup.primaryComponent (Pic k F) l) (X : T.M),
          y.1 = Pic.push s x.1 → ((τ x : ThetaQuotientGroup T)) = cl T X → ((τ y : ThetaQuotientGroup T)) = cl T (σ • X)

def JacobianHasGeneratingPoints : Prop :=
  ∀ (p : ℕ) (K₂ k Ω : Type) [Field K₂] [Field k] [Field Ω] [Algebra K₂ k] [Algebra K₂ Ω] [Algebra k Ω]
    [IsScalarTower K₂ k Ω], p.Prime → IsUniversalDomain p K₂ k Ω → ∀ (C : Cv K₂ Ω), C.IsCurveModelWithThetaCharacteristic →
    ∀ (T : ThetaVarietyData K₂ Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
      (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K₂ k Ω) T Φ d η iJ → T.IsThetaVariety p k C.g →
    ∃ (r : ℕ) (Ef : Fin r → IntermediateField k Ω) (z : Fin r → T.M), PointsGenerateAfterReduction k T Ef z

def GaloisTorsionMapsFromHom : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] (K₂ k Ω : Type) [Field K₂] [Field k] [Field Ω] [Algebra K₂ k]
    [Algebra K₂ Ω] [Algebra k Ω] [IsScalarTower K₂ k Ω], p.Prime → IsUniversalDomain p K₂ k Ω →
    (∃ s : Finset K₂, Subfield.closure (s : Set K₂) = ⊤) → l ≠ p →
    ∀ (h h' : ℕ) (T T' : ThetaVarietyData K₂ Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
    (∃ (r : ℕ) (Ef : Fin r → IntermediateField k Ω) (z : Fin r → T.M), PointsGenerateAfterReduction k T Ef z) →
    (∃ (r : ℕ) (Ef : Fin r → IntermediateField k Ω) (z : Fin r → T'.M), PointsGenerateAfterReduction k T' Ef z) →
    ∀ ψ : AddCommGroup.primaryComponent (ThetaQuotientGroup T) l →+ AddCommGroup.primaryComponent (ThetaQuotientGroup T') l,
      (∀ (σ : Ω ≃ₐ[K₂] Ω) (y z : AddCommGroup.primaryComponent (ThetaQuotientGroup T) l) (X : T.M) (X' : T'.M),
        (y : ThetaQuotientGroup T) = cl T X → (z : ThetaQuotientGroup T) = cl T (σ • X) → ((ψ y : ThetaQuotientGroup T')) = cl T' X' →
          ((ψ z : ThetaQuotientGroup T')) = cl T' (σ • X')) →
      ∀ n : ℕ, ∃ (r : ℕ) (u : Fin r → (ThetaQuotientGroup T →+ ThetaQuotientGroup T')) (c : Fin r → ℤ), (∀ i, u i ∈ Hom k T T') ∧
        ∀ y : AddCommGroup.primaryComponent (ThetaQuotientGroup T) l, l ^ n • y = 0 →
          ((ψ y : ThetaQuotientGroup T')) = ∑ i, c i • u i (y : ThetaQuotientGroup T)

end PadicSections.G.ZarhinThetaJacobians
