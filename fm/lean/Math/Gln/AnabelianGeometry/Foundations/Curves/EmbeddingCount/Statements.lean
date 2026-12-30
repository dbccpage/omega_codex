import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrbitReduction.SingleReductionStatement

noncomputable section

open Classical

namespace PadicSections.G.Statements₇

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence

def CoF : Prop :=
  ∀ (p : ℕ) (k F E Ω : Type) [Field k] [Field F] [Field E] [Field Ω] [Algebra k F] [Algebra k E]
    [Algebra k Ω], p.Prime → CharP k p → IsAlgClosed k → IsAlgClosed Ω → IsFunField k F →
    IsFunField k E → ∀ (a : F →ₐ[k] E) (ι₀ : F →ₐ[k] Ω), ∃ κ : ℕ, ∀ (q : HPlace k F)
      (s : ValuationSubring Ω), s.comap ι₀.toRingHom = q.1 →
      ∃ D₁ : HDiv k E, IsDivisorPullback₂ a (Finsupp.single q 1) D₁ ∧ ∀ W : HPlace k E,
        ((p ^ κ * Nat.card {τ : E →ₐ[k] Ω // τ.comp a = ι₀ ∧ s.comap τ.toRingHom = W.1} : ℕ) : ℤ) =
          D₁ W

def CoX : Prop :=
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
    ∀ (E : Type) [Field E] [Algebra k E] (a : Fk →ₐ[k] E) (b : Fk' →ₐ[k] E) (ι : E →ₐ[k] Ω), IsFunField k E ∧ (∀ W : HPlace k E, ∃ V : HPlace k Fk, W.1.comap a.toRingHom = V.1) ∧
        (∀ f : Fk, j f ∈ P.1 ∧ ι (a f) = C.vl P (j f)) ∧
        (∀ f : Fk', j' f ∈ Q.1 ∧ ι (b f) = C'.vl Q (j' f)) ∧
        IntermediateField.adjoin k (Set.range (fun f => ι (a f)) ∪ Set.range (fun f => ι (b f))) =
          ι.fieldRange →
    ∀ (w : ValuationSubring Ω) (W : ValuationSubring E),
      Nat.card {V : C'.CurvePlace₂ // ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ (IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : Set Ω), σ c = c) ∧
            C'.gp σ Q = V ∧ w.comap ((σ : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) = W} =
        Nat.card {τ : E →ₐ[k] Ω // τ.comp a = ι.comp a ∧ w.comap τ.toRingHom = W}

end PadicSections.G.Statements₇
