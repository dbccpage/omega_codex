import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.HeckePolysInterpolate
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem kF_le {B : Base} (D : Datum B) : D.kF ≤ D.K := sup_le D.hEK D.hFK

def DihedralSplittingFieldDatum : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), D.SatisfiesStandingConditions → D.S0p →
  ∃ (K2 : Fld) (_ : NumberField K2) (h2 : D.kF ≤ K2) (L : DatumLiesOver (D.noR D.K (kF_le D)) (D.noR K2 h2)),
    A.IsCharFieldExtension K2 ∧ A.Mid K2 ∧ A.Mid D.K ∧ Reach D.K K2 ∧ (D.noR K2 h2).IsGal ∧ (D.noR D.K (kF_le D)).IsGal ∧
    ContainsBadPlacesAbove (D.noR D.K (kF_le D)) (D.noR K2 h2) ∧ (∀ c : Coef B, ∀ s, L.sm c s = s) ∧
    ∀ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f : AbsGaloisRat), Lies P w → IsFrob D.K P f →
      ∃ w' : RamanujanSelberg.Pl K2, Lies P w' ∧ ((B.p : 𝓞 D.K) ∉ w.asIdeal → (B.p : 𝓞 K2) ∉ w'.asIdeal) ∧
        (A.ω f = 1 → IsFrob K2 P f ∧ LiesOverWithResidueDegree w' w 1) ∧ (A.ω f = -1 → IsFrob K2 P (f ^ 2) ∧ LiesOverWithResidueDegree w' w 2)

def FiniteDomainMapAndCompositum : Prop :=
  (∀ (S T1 T2 : Type) [CommRing S] [CommRing T1] [IsDomain T1] [CommRing T2] [IsDomain T2] [Algebra S T1] [Algebra S T2]
    (f : T2 →+* T1), Function.Injective (algebraMap S T1) → Module.Finite S T1 → Algebra.IsIntegral S T2 →
    (∀ s, f (algebraMap S T2 s) = algebraMap S T1 s) → Function.Injective f ∧ f.Finite) ∧
  ∀ (T1 T2 I : Type) [CommRing T1] [IsDomain T1] [CommRing T2] [IsDomain T2] [CommRing I] [IsDomain I]
    (f : T2 →+* T1) (α : T2 →+* I), Function.Injective f → f.Finite → Function.Injective α →
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (ι : I →+* R) (g : T1 →+* R), Function.Injective ι ∧ ι.Finite ∧
      Function.Injective g ∧ g.comp f = ι.comp α ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (e : I →+* L), ∃ x : R →+* L, x.comp ι = e

def PPt : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → AxisWeightMapUnique → DescentsExistUnique → DescentsToralLevelZero →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), D.SatisfiesStandingConditions → D.S0p → A.ValIn c →
  ∀ (K2 : Fld) [NumberField K2] (h2 : D.kF ≤ K2) (L : DatumLiesOver (D.noR D.K (kF_le D)) (D.noR K2 h2)),
    A.IsCharFieldExtension K2 → A.Mid K2 → (∀ s, L.sm c s = s) →
  ∀ (𝔊1 : Loci (D.noR D.K (kF_le D)) c) (φ1 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕1 : FamilyThroughAnchor 𝔊1 φ1),
  ∀ (𝔊2 : Loci (D.noR K2 h2) c) (φ2 : RamanujanSelberg.G K2 D.N → ℂ) (𝓕2 : FamilyThroughAnchor 𝔊2 φ2),
    A.IsDescE 1 D.K φ1 → A.IsDescE 1 K2 φ2 → 𝓕1.χ0.IsOrigin → 𝓕2.χ0.IsOrigin →
  ∀ (f : 𝓕2.TT →+* 𝓕1.TT) (α : 𝓕2.TT →+* A.AxisIwasawaAlgebra c) (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j), IsFamilyBaseChangeMap 𝓕2 𝓕1 L f → Function.Injective α →
    (∀ s : WeightDiamondIwasawaAlgebra (D.noR K2 h2) c, α (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕2) s) =
      iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst (WeightGroup D) (Dg (D.noR K2 h2)))) (hj.1.comp continuous_fst) s) →
    (∀ (w : RamanujanSelberg.Pl K2) P f, (B.p : 𝓞 K2) ∉ w.asIdeal → Lies P w → IsFrob K2 P f →
      (𝓕2.FamilyHeckePolynomial fun _ => w).map α = (A.InducedAxisMatrix c f⁻¹).charpolyRev) →
  ∀ η e (y : 𝓕1.TT →+* Ql B.p) φ, A.Ari η → A.EvI η e → y.comp f = e.comp α → A.IsDescE η D.K φ →
    ∀ w a, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a → (𝓕1.FamilyHeckePolynomial fun _ => w).map y = hp B a

def CoefficientRingExists : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), D.SatisfiesStandingConditions → D.S0p →
  ∃ c : Coef B, A.ValIn c ∧ (∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) ∧
    ∀ φ1, A.IsDescE 1 D.K φ1 → ∀ χ : Arith (D.noR D.K (kF_le D)), χ.IsOrigin → ContainsEigenvalues c χ φ1 ∧
      ∀ w, (D.noR D.K (kF_le D)).LiesAbovePlaceSet₂ (↑(D.noR D.K (kF_le D)).S0 \ (D.noR D.K (kF_le D)).P) w → IcO c w φ1

def N_join : Prop := DihedralSplittingFieldDatum → FiniteDomainMapAndCompositum → PPt → CoefficientRingExists → HeckePolysInterpolateImplication
def CoefficientRingExistsReduction : Prop := (∀ [CanP], AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → DescentsExistUnique → DescentsToralLevelZero → DescentRationality → CoefficientRingExists)
end ArtinGalois.Fam.HeckePolysInterpolate
