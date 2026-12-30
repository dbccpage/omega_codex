import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.SimplePointComponents
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F11_one
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option genInjectivity false
set_option genSizeOf false

def Hyps [CanP] : Prop :=
  Up ∧ CoefficientRingProperties ∧ WeightRingProperties ∧ FinOrderCharsZariskiDense ∧ FamilyThroughAnchorTheorems ∧ ArtinGalois.FA.CharpolyRootsAtPoint ∧ ArtinGalois.FA.NormalDomainTensorNormal

section clauses
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  (𝓕 : FamilyThroughAnchor 𝔊 φ0) {b : FiniteOrderDiamondBase D c} (Z : Over b 𝓕.A) (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n))

def C1 : Prop := ∃ d, ∀ᶠ n in NatHyperfilter₂, IsHida 𝔊 n (Zn n) ∧ Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ≤ d

def C2 : Prop := ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∀ᶠ n in NatHyperfilter₂, ∃! yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn

def ExistsUniqueHidaLimit : Prop :=
  ∀ f : ∀ n, (Zn n).bar, ∃! g : Z.bar, ∀ χ y Fs (yn : ∀ n, (Zn n).bar →+* Ql B.p), 𝓕.ZAppr Z χ y Fs →
      (∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n)) → Tendsto (fun n => yn n (f n)) NatHyperfilter₂ (𝓝 (y g))

def HidaLimitSecondClause : Prop :=
  ∀ f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c'), ∃! g : Z.ext (oW b.c'), ∀ χ y Fs (yn : ∀ n, (Zn n).bar →+* Ql B.p)
      (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p) (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), 𝓕.ZAppr Z χ y Fs →
      Y.comp (Z.eL _) = (cstQ B.p).comp y → (∀ o : b.c'.WW, Y (Z.eR _ (algebraMap b.c'.WW _ o)) = o.1) →
      (∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n) ∧
        (Yn n).comp ((Zn n).eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp (yn n) ∧
        ∀ o : b.c'.Br, Yn n ((Zn n).eR _ (algebraMap b.c'.Br _ o)) = o.1) →
      ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y g)

def Sep : Prop :=
  ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∃ (s : bT D c) (P : Polynomial (WeightIwasawaAlgebra D b.c')),
    P.Monic ∧ P.eval₂ Z.bB (Z.bT (𝓕.π s)) = 0 ∧ y ((derivative P).eval₂ Z.bB (Z.bT (𝓕.π s))) ≠ 0 ∧
    (∀ i, IsIwasawaUltralimit B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).coeff i) (P.coeff i)) ∧
    ∀ᶠ n in NatHyperfilter₂, (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ∧
      P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z
end clauses

def SeparatedHidaFamiliesExist : Prop := ∀ [CanP], Hyps → AllF fun _ D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
  ∃ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), C1 (𝔊 := 𝔊) Zn ∧ C2 𝓕 Z Zn ∧ Sep 𝓕 Z Zn

def PDense : Prop := ∀ [CanP], Hyps → AllF fun _ D c _ _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
  ∀ h : Z.bar, h ≠ 0 → ∃ χ y Fs, 𝓕.ZAppr Z χ y Fs ∧ y h ≠ 0

def HidaLimitOverExtendedWeights : Prop := ∀ [CanP], Hyps → AllF fun _ D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
  ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), C1 (𝔊 := 𝔊) Zn → C2 𝓕 Z Zn → Sep 𝓕 Z Zn → HidaLimitSecondClause 𝓕 Z Zn

def N_join : Prop := SeparatedHidaFamiliesExist → PDense → HidaLimitOverExtendedWeights → N_F11_1
def HidaFamiliesOfLimitEigensystem : Prop := SimplePointLimitEigensystem → SeparatedHidaFamiliesExist
end ArtinGalois.Fam.F11_one
