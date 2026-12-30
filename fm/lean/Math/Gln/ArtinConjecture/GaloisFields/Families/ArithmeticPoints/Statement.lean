import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.PointStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.HeckePointsOverArithmetic
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

abbrev IR {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (g : AbsGaloisRat) : Matrix (Fin B.p) (Fin B.p) (Ql B.p) :=
  (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val

def FrobeniusInQuadraticExtension : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (K2 : Fld) [NumberField K2], D.kF ≤ K2 → A.IsCharFieldExtension K2 →
  ∀ᶠ (w : RamanujanSelberg.Pl D.K) in cofinite, ∀ (P : Ideal Zb) (g : AbsGaloisRat), Lies P w → IsFrob D.K P g →
    ∃ w' : RamanujanSelberg.Pl K2, Lies P w' ∧ (A.ω g = 1 → IsFrob K2 P g ∧ LiesOverWithResidueDegree w' w 1) ∧
      (A.ω g = -1 → IsFrob K2 P (g ^ 2) ∧ LiesOverWithResidueDegree w' w 2)

def PSingle : Prop := AutomorphicInputs → DescentsExistUnique → DescentsToralLevelZero →
  ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (K2 : Fld) [NumberField K2], D.kF ≤ K2 → A.IsCharFieldExtension K2 → A.Mid K2 →
  ∀ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N → (∀ w : RamanujanSelberg.Pl D.K, (B.p : 𝓞 D.K) ∉ w.asIdeal → ∃ a, S.HasIsobaricSatakeParameters w a) →
    (∀ (w' : RamanujanSelberg.Pl K2) (w : RamanujanSelberg.Pl D.K) (e : ℕ) a P g, (B.p : 𝓞 K2) ∉ w'.asIdeal → LiesOverWithResidueDegree w' w e → Lies P w' →
      IsFrob K2 P g → S.HasIsobaricSatakeParameters w a → hp B (a.map (· ^ e)) = (IR A η g⁻¹).charpolyRev) →
    S.r = 1 ∧ ∀ i, S.x i = 0

def HeckeRootProductIsDeterminant : Prop := ∀ [CanP], FrobeniusInQuadraticExtension → Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → AxisWeightMapUnique → DescentsExistUnique → DescentsToralLevelZero →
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
  ∀ η e (y : 𝓕1.TT →+* Ql B.p), A.Ari η → A.EvI η e → y.comp f = e.comp α →
    ∀ᶠ (w : RamanujanSelberg.Pl D.K) in cofinite, ∀ P g, Lies P w → IsFrob D.K P g →
      ((𝓕1.FamilyHeckePolynomial fun _ => w).map y).coeff B.p = (-1) ^ B.p * (IR A η g⁻¹).det

def N_join : Prop := FrobeniusInQuadraticExtension → HeckeRootProductIsDeterminant → PSingle → ArtinGalois.Fam.HeckePolysInterpolate.DihedralFamilyPointProperty
end ArtinGalois.Fam.HeckePointsOverArithmetic
