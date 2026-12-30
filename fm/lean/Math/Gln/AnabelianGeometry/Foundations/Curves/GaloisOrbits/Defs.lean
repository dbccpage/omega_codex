import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.EffectivePartStatement

noncomputable section

open Classical

namespace PadicSections.G.OrbitCorrespondence

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def Orb {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (L : Set Ω) (Q : C.CurvePlace₂)
    (O : C.Dv) : Prop :=
  {V : C.CurvePlace₂ | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ Q = V}.Finite ∧
    ∀ V : C.CurvePlace₂, O V = if ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ Q = V then 1 else 0

def CoDec : Prop :=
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
    ∃ (r : ℕ) (Q : Fin r → C'.CurvePlace₂) (μ : Fin r → ℤ) (O : Fin r → C'.Dv) (Dc : C'.Dv),
      D₁ = Dc + ∑ i, μ i • O i ∧ (∀ V ∈ Dc.support, C'.IsRationalPointOver (k0 K k Ω) V) ∧
      ∀ i, Orb C' (IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : Set Ω) (Q i) (O i) ∧
        ¬ C'.IsRationalPointOver (k0 K k Ω) (Q i)

def OrbitReductionCorrespondence : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  ∀ (C C' : Cv K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (Φ' : C'.Frm) (d' : C'.Dv → Ω)
    (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ) (iJ' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F))
    (Fk Fk' : Type) [Field Fk] [Field Fk'] [Algebra k Fk] [Algebra k Fk'] (j : Fk →+* C.F)
    (e : HPlace k Fk → C.CurvePlace₂) (j' : Fk' →+* C'.F) (e' : HPlace k Fk' → C'.CurvePlace₂),
    C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic → C.IsJacobianData (k0 K k Ω) T Φ d η iJ → C'.IsJacobianData (k0 K k Ω) T' Φ' d' η' iJ' →
    IsFunField k Fk → IsFunField k Fk' → CarriesFunctionFieldToCurve C (k0 K k Ω) C.g j e → CarriesFunctionFieldToCurve C' (k0 K k Ω) C'.g j' e' →
    ∀ (P : C.CurvePlace₂), C.IsGenericPointOver (k0 K k Ω) P → ∀ (Q : C'.CurvePlace₂) (O : C'.Dv),
      Orb C' (IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : Set Ω) Q O →
      ¬ C'.IsRationalPointOver (k0 K k Ω) Q →
    ∃ (κ : ℕ) (E : Type) (_ : Field E) (_ : Algebra k E), IsFunField k E ∧
      ∃ (a : Fk →ₐ[k] E) (b : Fk' →ₐ[k] E),
        (∀ W : HPlace k E, ∃ V : HPlace k Fk, W.1.comap a.toRingHom = V.1) ∧
        ∀ (q q₀ : HPlace k Fk) (s s₀ : Sp Ω), s.IsSpecializationOver (k0 K k Ω) → s₀.IsSpecializationOver (k0 K k Ω) →
        ∀ (w w₀ : ValuationSubring C.F) (rd : w →+* C.F) (rd₀ : w₀ →+* C.F) (rp rp₀ : C.CurvePlace₂ → C.CurvePlace₂),
          C.IsCurveReductionAlong (k0 K k Ω) s w rd rp → C.IsCurveReductionAlong (k0 K k Ω) s₀ w₀ rd₀ rp₀ → rp P = e q → rp₀ P = e q₀ →
        ∀ (v v₀ : ValuationSubring C'.F) (rv : v →+* C'.F) (rv₀ : v₀ →+* C'.F) (rp' rp₀' : C'.CurvePlace₂ → C'.CurvePlace₂),
          C'.IsCurveReductionAlong (k0 K k Ω) s v rv rp' → C'.IsCurveReductionAlong (k0 K k Ω) s₀ v₀ rv₀ rp₀' →
        ∀ (D' : HDiv k E) (D'' : HDiv k Fk'),
          IsDivisorPullback₂ a (Finsupp.single q 1 - Finsupp.single q₀ 1) D' → IsDivisorPushforward b D' D'' →
            p ^ κ • (Finsupp.mapDomain rp' O - Finsupp.mapDomain rp₀' O) = Finsupp.mapDomain e' D''

end PadicSections.G.OrbitCorrespondence
