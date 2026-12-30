import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.HeckePolysInterpolate
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

def DihedralFamilyPointProperty : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → AxisWeightMapUnique → DescentsExistUnique → DescentsToralLevelZero →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), D.SatisfiesStandingConditions → D.S0p → A.ValIn c → (∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) →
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
def DihedralFamilyExistenceReduction₂ : Prop := DihedralSplittingFieldDatum → FiniteDomainMapAndCompositum → DihedralFamilyPointProperty → CoefficientRingExists → HeckePolysInterpolateImplication
end ArtinGalois.Fam.HeckePolysInterpolate
