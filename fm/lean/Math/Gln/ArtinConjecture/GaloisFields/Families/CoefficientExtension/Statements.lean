import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.Statements
set_option autoImplicit false
open Filter Polynomial
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGalois.Fam.UnramifiedIwasawaPoints
open ArtinGalois.Fam

def IsFiniteOrderCharacterPoint {B : Base} {D : Datum B} {c' : Coef B} (x : WeightIwasawaAlgebra D c' →+* Ql B.p) : Prop :=
  (∀ o : c'.O, x (algebraMap c'.O _ o) = o) ∧ ∀ g : WeightGroup D, IsOfFinOrder (x (ArtinSoluble.Iwasawa.of c'.O g))

def IsUnramifiedLinearExtension {B : Base} {D : Datum B} {c' : Coef B} (x : WeightIwasawaAlgebra D c' →+* Ql B.p)
    (φ : ArtinSoluble.Iwasawa c'.Br (WeightGroup D) →+* ℂ_[B.p]) : Prop :=
  φ.comp (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (integersToCompletedUnramified c')) = (algebraMap (Ql B.p) ℂ_[B.p]).comp x ∧
    ∀ o : c'.Br, φ (algebraMap c'.Br _ o) = o.1

def ExW {B : Base} {D : Datum B} {c' : Coef B} (x : WeightIwasawaAlgebra D c' →+* Ql B.p)
    (Φ : ArtinSoluble.Iwasawa c'.WW (WeightGroup D) →+* PadicComplexUltrapower B.p) : Prop :=
  Φ.comp (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (oW c')) = (cstQ B.p).comp x ∧ ∀ o : c'.WW, Φ (algebraMap c'.WW _ o) = o.1

def PIw [CanP] : Prop := CoefficientRingProperties → WeightRingProperties → ∀ (B : Base) (D : Datum B) (c' : Coef B),
  (∀ x : WeightIwasawaAlgebra D c' →+* Ql B.p, IsFiniteOrderCharacterPoint x → ∀ a, ‖x a‖ ≤ 1) ∧
  (∀ x : WeightIwasawaAlgebra D c' →+* Ql B.p, IsFiniteOrderCharacterPoint x → ∃ φ, IsUnramifiedLinearExtension x φ) ∧
  (∀ x : WeightIwasawaAlgebra D c' →+* Ql B.p, IsFiniteOrderCharacterPoint x → ∃ Φ, ExW x Φ) ∧
  (∀ x : WeightIwasawaAlgebra D c' →+* Ql B.p, IsFiniteOrderCharacterPoint x → ∀ φ, IsUnramifiedLinearExtension x φ → ∀ r, ‖φ r‖ ≤ 1) ∧
  (∀ (a : ℕ → WeightIwasawaAlgebra D c') (a' : WeightIwasawaAlgebra D c'), IsIwasawaUltralimit B.p a a' → ∀ x : WeightIwasawaAlgebra D c' →+* Ql B.p, IsFiniteOrderCharacterPoint x →
    ArtinSoluble.Ultra.HasLim (fun n => algebraMap (Ql B.p) ℂ_[B.p] (x (a n))) (cstQ B.p (x a'))) ∧
  ∀ r : ℕ → ArtinSoluble.Iwasawa c'.Br (WeightGroup D), ∃ r' : ArtinSoluble.Iwasawa c'.WW (WeightGroup D),
    ∀ (x : WeightIwasawaAlgebra D c' →+* Ql B.p) (φ : ℕ → ArtinSoluble.Iwasawa c'.Br (WeightGroup D) →+* ℂ_[B.p]) Φ, IsFiniteOrderCharacterPoint x →
      (∀ᶠ n in NatHyperfilter₂, IsUnramifiedLinearExtension x (φ n)) → ExW x Φ → ArtinSoluble.Ultra.HasLim (fun n => φ n (r n)) (Φ r')

def DerivativeClearsDenominators [CanP] : Prop := CoefficientRingProperties → WeightRingProperties → ∀ (B : Base) (D : Datum B) (c : Coef B) (b : FiniteOrderDiamondBase D c) (T : Type) [CommRing T]
  (W : Over b T) (t : W.Z), (minpoly (WeightIwasawaAlgebra D b.c') t).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') W.Z →
  ∀ f : W.ext (integersToCompletedUnramified b.c'),
    (∃ q : (ArtinSoluble.Iwasawa b.c'.Br (WeightGroup D))[X], q.natDegree < (minpoly (WeightIwasawaAlgebra D b.c') t).natDegree ∧
      W.eL _ (algebraMap W.Z W.bar (aeval t (derivative (minpoly (WeightIwasawaAlgebra D b.c') t)))) * f =
        q.eval₂ (W.eR _) (W.eL _ (algebraMap W.Z W.bar t))) ∧
    ∃ Q : (ArtinSoluble.Iwasawa b.c'.Br (WeightGroup D))[X], Q.Monic ∧ Q.natDegree = (minpoly (WeightIwasawaAlgebra D b.c') t).natDegree ∧
      Q.eval₂ (W.eR _) f = 0

def TensorIntegrallyClosed [CanP] : Prop := CoefficientRingProperties → WeightRingProperties → ArtinGalois.FA.NormalDomainTensorNormal → ∀ (B : Base) (D : Datum B) (c : Coef B) (b : FiniteOrderDiamondBase D c)
  (T : Type) [CommRing T] (W : Over b T),
  IsIntegrallyClosed (W.ext (oW b.c')) ∧ ∀ a : W.bar, a ≠ 0 → W.eL (oW b.c') a ∈ nonZeroDivisors (W.ext (oW b.c'))

def PDenseW : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → AllF fun B D c _ _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
  ∀ h : Z.ext (oW b.c'), h ≠ 0 → ∃ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
    (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p), 𝓕.ZAppr Z χ y Fs ∧
    Y.comp (Z.eL _) = (cstQ B.p).comp y ∧ (∀ o : b.c'.WW, Y (Z.eR _ (algebraMap b.c'.WW _ o)) = o.1) ∧ Y h ≠ 0

def IwasawaPointExtensionForall : Prop := ∀ [CanP], PIw
def DerivativeClearsDenominatorsForall : Prop := ∀ [CanP], DerivativeClearsDenominators
def TensorIntegrallyClosedForall : Prop := ∀ [CanP], TensorIntegrallyClosed
def N_join : Prop := IwasawaPointExtensionForall → DerivativeClearsDenominatorsForall → TensorIntegrallyClosedForall → PDenseW → ArtinGalois.Fam.F11_one.HidaLimitOverExtendedWeights
end ArtinGalois.Fam.UnramifiedIwasawaPoints
