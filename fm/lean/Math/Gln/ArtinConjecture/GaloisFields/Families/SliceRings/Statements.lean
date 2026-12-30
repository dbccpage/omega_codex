import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

section hida
variable {b : FiniteOrderDiamondBase D c} {T : Type} [CommRing T]
def Over.bB (Z : Over b T) : WeightIwasawaAlgebra D b.c' →+* Z.bar := (algebraMap Z.Z Z.bar).comp (algebraMap _ Z.Z)
def Over.bT (Z : Over b T) : T →+* Z.bar := (algebraMap Z.Z Z.bar).comp Z.ρ
def Via {S R : Type} [CommRing S] [CommRing R] (_f : S →+* R) : Type := R
instance {S R : Type} [CommRing S] [CommRing R] (f : S →+* R) : CommRing (Via f) := inferInstanceAs (CommRing R)
instance {S R : Type} [CommRing S] [CommRing R] (f : S →+* R) : Algebra S (Via f) := RingHom.toAlgebra (S := Via f) f
abbrev Over.ext (Z : Over b T) {R : Type} [CommRing R] (f : b.c'.O →+* R) : Type :=
  Via Z.bB ⊗[WeightIwasawaAlgebra D b.c'] Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f)
def Over.eL (Z : Over b T) {R : Type} [CommRing R] (f : b.c'.O →+* R) : Z.bar →+* Z.ext f :=
  Algebra.TensorProduct.includeLeftRingHom (A := Via Z.bB)
def Over.eR (Z : Over b T) {R : Type} [CommRing R] (f : b.c'.O →+* R) : ArtinSoluble.Iwasawa R (WeightGroup D) →+* Z.ext f :=
  (Algebra.TensorProduct.includeRight (R := WeightIwasawaAlgebra D b.c') (A := Via Z.bB)
    (B := Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f))).toRingHom
variable {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
def FamilyThroughAnchor.ZAppr (𝓕 : FamilyThroughAnchor 𝔊 φ0) (Z : Over b 𝓕.A) (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  (∀ o : b.c'.O, y (Z.bB (algebraMap b.c'.O _ o)) = o) ∧ 𝔊.good _ (y.comp (Z.bT.comp 𝓕.π)) ∧ IsOfFinOrder χ.μ ∧
  EvSr χ (y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A))) ∧ LimOf χ (y.comp (Z.bT.comp 𝓕.π)) Fs ∧
  ∀ᶠ n in NatHyperfilter₂, IsInv (Fs n)
def FormLiesOnHidaFamily {n : ℕ} (Zn : Over b (AbstractLevelHeckeAlgebra D c n)) (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ)
    (yn : Zn.bar →+* Ql B.p) : Prop := yn.comp Zn.bB = x ∧ EvF n χ φ (yn.comp Zn.bT)
end hida

def HidaFamilyLimitTheorem : Prop := AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
  ∃ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n),
    (∃ d, ∀ᶠ n in NatHyperfilter₂, IsHida 𝔊 n (Zn n) ∧ Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ≤ d) ∧
    (∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∀ᶠ n in NatHyperfilter₂, ∃! yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn) ∧
    (∀ f : ∀ n, (Zn n).bar, ∃! g : Z.bar, ∀ χ y Fs (yn : ∀ n, (Zn n).bar →+* Ql B.p), 𝓕.ZAppr Z χ y Fs →
      (∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n)) → Tendsto (fun n => yn n (f n)) NatHyperfilter₂ (𝓝 (y g))) ∧
    ∀ f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c'), ∃! g : Z.ext (oW b.c'), ∀ χ y Fs (yn : ∀ n, (Zn n).bar →+* Ql B.p)
      (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p) (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), 𝓕.ZAppr Z χ y Fs →
      Y.comp (Z.eL _) = (cstQ B.p).comp y → (∀ o : b.c'.WW, Y (Z.eR _ (algebraMap b.c'.WW _ o)) = o.1) →
      (∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n) ∧
        (Yn n).comp ((Zn n).eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp (yn n) ∧
        ∀ o : b.c'.Br, Yn n ((Zn n).eR _ (algebraMap b.c'.Br _ o)) = o.1) →
      ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y g)

section slice
variable {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0}
structure Slice (a : Axis A 𝓕) (b : FiniteOrderDiamondBase D c) where
  Λ : Type
  [cr : CommRing Λ]
  [dom : IsDomain Λ]
  [nor : IsIntegrallyClosed Λ]
  [alg : Algebra (A.IW b.c') Λ]
  inj : Function.Injective (algebraMap (A.IW b.c') Λ)
  fin : Module.Finite (A.IW b.c') Λ
  s : 𝓕.HeckeRingScalarExtension →+* Λ
  sO : ∀ (o : c.WW) (o' : b.c'.WW), o.1 = o'.1 →
    s (𝓕.sW (algebraMap c.WW _ o)) = algebraMap (A.IW b.c') Λ (algebraMap b.c'.WW _ o')
  sG : ∀ (w : WeightGroup D) (e : Dg D), s (𝓕.sW (ArtinSoluble.Iwasawa.of c.WW (w, e))) =
    algebraMap (A.IW b.c') Λ (ArtinSoluble.Iwasawa.of _ (a.j w) * algebraMap b.c'.WW _ (oW b.c' (b.δ e : b.c'.O)))
  good : 𝓕.Good ((algebraMap Λ (FractionRing Λ)).comp (s.comp 𝓕.toW))
  P : Ideal Λ
  [prime : P.IsPrime]
  ov : P.comap s = a.ExtendedHeckeIdeal
attribute [instance] Slice.cr Slice.dom Slice.nor Slice.alg Slice.prime
variable {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}
def Slice.IsFiniteOrderSlicePoint (S : Slice a b) (X : S.Λ →+* PadicComplexUltrapower B.p) : Prop :=
  (∀ o : b.c'.WW, X (algebraMap (A.IW b.c') _ (algebraMap b.c'.WW _ o)) = o.1) ∧
  ∀ g, IsOfFinOrder (X (algebraMap (A.IW b.c') _ (ArtinSoluble.Iwasawa.of _ g)))
def FiniteOrderDiamondBase.IsDiamondEvaluation (b : FiniteOrderDiamondBase D c) (f : ArtinSoluble.Iwasawa c.O (Dg D) →+* b.c'.O) : Prop :=
  (∀ o, f (algebraMap c.O _ o) = Coef.inc b.le o) ∧ ∀ e, f (ArtinSoluble.Iwasawa.of _ e) = b.δ e
end slice

def SliceBasicProperties : Prop := AllAx fun B _ _ A _ _ 𝓕 a => ∀ b (S : Slice a b),
  (∀ (Λ' : Type) [CommRing Λ'] [IsDomain Λ'] [IsIntegrallyClosed Λ'] [Algebra S.Λ Λ'] [Module.Finite S.Λ Λ']
    (P' : Ideal Λ'), Function.Injective (algebraMap S.Λ Λ') → P'.IsPrime → P'.comap (algebraMap S.Λ Λ') = S.P →
    ∃ (S' : Slice a b) (e : S'.Λ ≃+* Λ'), (∀ t, e (S'.s t) = algebraMap _ _ (S.s t)) ∧
      (∀ u, e (algebraMap (A.IW b.c') S'.Λ u) = algebraMap _ Λ' (algebraMap (A.IW b.c') S.Λ u)) ∧ P'.comap e = S'.P) ∧
  (∃ (Z : Over b 𝓕.A) (z : Z.ext (oW b.c') →+* S.Λ), 𝓕.IsGoodComponent Z ∧
    (∀ t : 𝓕.A, z (Z.eL _ (Z.bT t)) = S.s (𝓕.toW (algebraMap _ _ t))) ∧
    ∀ u, z (Z.eR _ u) = algebraMap (A.IW b.c') _ (iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) ∧
  ∃ h : S.Λ, h ≠ 0 ∧ ∀ X : S.Λ →+* PadicComplexUltrapower B.p, S.IsFiniteOrderSlicePoint X → X h ≠ 0 → 𝓕.ClW (X.comp S.s)

def SliceCompleteLocal : Prop := AllAx fun B D c A _ _ 𝓕 a => ∀ b (S : Slice a b),
  IsNoetherianRing S.Λ ∧ CharZero S.Λ ∧ (∃ _ : IsLocalRing S.Λ, IsAdicComplete (IsLocalRing.maximalIdeal S.Λ) S.Λ) ∧
  IsLocalHom S.s ∧ (∀ x : S.Λ, ∃ o : c.WW, ¬ IsUnit (x - S.s (𝓕.sW (algebraMap c.WW _ o)))) ∧
  (∀ e : Dg D, IsOfFinOrder (S.s (𝓕.sW (ArtinSoluble.Iwasawa.of c.WW (1, e))))) ∧
  S.P.height = 1 ∧ (B.p : S.Λ) ∈ S.P ∧
  ∃ ι : A.IW c ⧸ (Ideal.span {(B.p : A.IW c)}).radical →+* S.Λ ⧸ S.P, Function.Injective ι ∧ ι.Finite ∧
    ∀ t, ι (Ideal.Quotient.mk _ (a.αW t)) = Ideal.Quotient.mk _ (S.s t)

def SliceExistenceAndDensity : Prop := AllAx fun _ D c _ _ _ _ a =>
  (∃ h : ArtinSoluble.Iwasawa c.O (Dg D), h ≠ 0 ∧ ∀ (b : FiniteOrderDiamondBase D c) f, b.IsDiamondEvaluation f → f h ≠ 0 → Nonempty (Slice a b)) ∧
  ∀ (ι : Type) (b : ι → FiniteOrderDiamondBase D c) (S : ∀ i, Slice a (b i)),
    (∀ h : ArtinSoluble.Iwasawa c.O (Dg D), (∀ i f, (b i).IsDiamondEvaluation f → f h = 0) → h = 0) → ∀ t, (∀ i, (S i).s t = 0) → t = 0

end ArtinGalois.Fam
