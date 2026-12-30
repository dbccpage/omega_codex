import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences

noncomputable section

open Classical

namespace PadicSections.G.CorrespondenceCore

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def CoR : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C : Cv K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsCurveModelWithThetaCharacteristic → C.IsJacobianData (k0 K k Ω) T Φ d η i →
  ∀ y : T.M, ∃ (y₁ : T.M) (D₁ : C.Dv) (m : ℕ), cl T y₁ = cl T y ∧ 0 ≤ D₁ ∧ C.ℓ D₁ = 1 ∧
    (i y₁ : C.Dv) = D₁ - C.nInf (m : ℤ)

def CoCore : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  ∀ (C C' : Cv K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (Φ' : C'.Frm) (d' : C'.Dv → Ω)
    (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ) (iJ' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F))
    (Fk Fk' : Type) [Field Fk] [Field Fk'] [Algebra k Fk] [Algebra k Fk'] (j : Fk →+* C.F)
    (e : HPlace k Fk → C.CurvePlace₂) (j' : Fk' →+* C'.F) (e' : HPlace k Fk' → C'.CurvePlace₂),
    C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic → C.IsJacobianData (k0 K k Ω) T Φ d η iJ → C'.IsJacobianData (k0 K k Ω) T' Φ' d' η' iJ' →
    IsFunField k Fk → IsFunField k Fk' → CarriesFunctionFieldToCurve C (k0 K k Ω) C.g j e → CarriesFunctionFieldToCurve C' (k0 K k Ω) C'.g j' e' →
    ∀ u ∈ Hom k T T', ∀ (n : ℕ) (P : C.CurvePlace₂) (z : T.M), C.IsGenericPointOver (k0 K k Ω) P →
      (iJ z : C.Dv) = C.pnt P - C.pnt C.inf → p ^ n • u ∈ Hom k T T' →
      (∀ y : T'.M, (p ^ n • u) (cl T z) = cl T' y →
        (T'.fl y : Set Ω) ⊆ IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω)) →
    ∀ (y₁ : T'.M) (D₁ : C'.Dv) (m : ℕ), (p ^ n • u) (cl T z) = cl T' y₁ → 0 ≤ D₁ → C'.ℓ D₁ = 1 →
      (iJ' y₁ : C'.Dv) = D₁ - C'.nInf (m : ℤ) →
    ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)),
      (∀ i, IsFunField k (E i)) ∧ ∃ (a : ∀ i, Fk →ₐ[k] E i) (b : ∀ i, Fk' →ₐ[k] E i) (c : Fin r → ℤ),
        (∀ i (W : HPlace k (E i)), ∃ V : HPlace k Fk, W.1.comap (a i).toRingHom = V.1) ∧
        ∀ (q q₀ : HPlace k Fk) (s s₀ : Sp Ω), s.IsSpecializationOver (k0 K k Ω) → s₀.IsSpecializationOver (k0 K k Ω) →
        ∀ (w w₀ : ValuationSubring C.F) (rd : w →+* C.F) (rd₀ : w₀ →+* C.F) (rp rp₀ : C.CurvePlace₂ → C.CurvePlace₂),
          C.IsCurveReductionAlong (k0 K k Ω) s w rd rp → C.IsCurveReductionAlong (k0 K k Ω) s₀ w₀ rd₀ rp₀ → rp P = e q → rp₀ P = e q₀ →
        ∀ (v v₀ : ValuationSubring C'.F) (rv : v →+* C'.F) (rv₀ : v₀ →+* C'.F) (rp' rp₀' : C'.CurvePlace₂ → C'.CurvePlace₂),
          C'.IsCurveReductionAlong (k0 K k Ω) s v rv rp' → C'.IsCurveReductionAlong (k0 K k Ω) s₀ v₀ rv₀ rp₀' →
        ∀ (D' : ∀ i, HDiv k (E i)) (D'' : Fin r → HDiv k Fk'),
          (∀ i, IsDivisorPullback₂ (a i) (Finsupp.single q 1 - Finsupp.single q₀ 1) (D' i) ∧ IsDivisorPushforward (b i) (D' i) (D'' i)) →
            (Finsupp.mapDomain rp' D₁ - Finsupp.mapDomain rp₀' D₁) - Finsupp.mapDomain e' (∑ i, c i • D'' i) ∈
              B.Prin Ω C'.F

end PadicSections.G.CorrespondenceCore
