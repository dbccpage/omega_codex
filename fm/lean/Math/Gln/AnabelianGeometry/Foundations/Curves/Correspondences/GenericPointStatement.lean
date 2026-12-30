import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences

noncomputable section

open Classical

namespace PadicSections.G.GenericPointStatement₂

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def CoB : Prop :=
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
    ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)),
      (∀ i, IsFunField k (E i)) ∧ ∃ (a : ∀ i, Fk →ₐ[k] E i) (b : ∀ i, Fk' →ₐ[k] E i) (c : Fin r → ℤ),
        (∀ i (W : HPlace k (E i)), ∃ V : HPlace k Fk, W.1.comap (a i).toRingHom = V.1) ∧
        ∀ (q q₀ : HPlace k Fk) (D' : ∀ i, HDiv k (E i)) (D'' : Fin r → HDiv k Fk') (X : T.M) (X' : T'.M),
          (iJ X : C.Dv) = Finsupp.mapDomain e (Finsupp.single q 1 - Finsupp.single q₀ 1) →
          (∀ i, IsDivisorPullback₂ (a i) (Finsupp.single q 1 - Finsupp.single q₀ 1) (D' i) ∧ IsDivisorPushforward (b i) (D' i) (D'' i)) →
          (iJ' X' : C'.Dv) = Finsupp.mapDomain e' (∑ i, c i • D'' i) →
            p ^ n • u (cl T X) = cl T' X'

end PadicSections.G.GenericPointStatement₂
