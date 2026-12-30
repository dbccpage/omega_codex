import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.Measures
import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.GaloisProperties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Statement
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0)
open ArtinSoluble.Main
variable {B : Base}
def toReciprocityData (Δ : Data B) : FamilySystemData B := ⟨Δ.d1, Δ.d2, Δ.d3, Δ.d4, Δ.d5, Δ.d6, Δ.d7, Δ.d8, Δ.d9, Δ.d10, Δ.d11, Δ.base, Δ.toC⟩
def Models (Δ : Data B) (Bz : Z.Base B.p) : Prop :=
  (∀ c (G : Ground Δ c), Nonempty (G.Model Bz)) ∧ ∀ c (G : Ground Δ c) (M : G.Model Bz), R.HasRho M.Y
def M_recip : Prop := FIn → SIn → K_ext → K_coord → ∀ (B : Base) (Δ : Data B) (Bz : Z.Base B.p), Models Δ Bz →
  SetEx (toReciprocityData Δ) ∧ Recip (toReciprocityData Δ)
def M_out : Prop := FIn → SIn → K_coord → K_fam → ∀ (B : Base) (Δ : Data B) (Bz : Z.Base B.p) (c : Coef B) (G : Ground Δ c)
  (M : G.Model Bz), Δ.Large c → G.D.F = Δ.d9.F →
  (∀ x : Pt (toReciprocityData Δ), Big (toReciprocityData Δ) x.c → x.D.F = Δ.d9.F → Fixed x) → R.FixedPrimes M.Y
def TopFive : Prop := ∀ (B : Base) (Δ : Data B) (Bz : Z.Base B.p), Models Δ Bz → Five (toReciprocityData Δ) →
  ∀ c, Δ.Large c → ∀ G : Ground Δ c, G.D.F = Δ.d9.F → ∀ M : G.Model Bz, R.FixedPrimes M.Y
def N_TopFive : Prop := FIn → SIn → R0_2 → ConjugateFrobeniusLemma → K_sk → K_ext → K_coord → K_fam → K_ax → CoefficientEnlargement → FamilyBaseChangeExistsUnique → FamilySystemExists →
  K_l1 → K_l2 → K_l3 → K_l4 → K_l5 → K_l6 → K_out → K_top → M_recip → M_out → TopFive

section
variable {Δ : FamilySystemData B} {D₀ : Datum B} {𝓦 : FamilySystem B.p} (ρ : IsPadicFamilySystem Δ D₀ 𝓦) (Bz : Z.Base B.p)
def IsTheta (θ : ∀ i k j, System (𝓦.D i).K.toSubgroup (𝓦.X i k j).TW) : Prop := ∀ i k j,
  (∀ w, (θ i k j).H w = ((𝓦.X i k j).H w).map (algebraMap _ _)) ∧
  ∃ X : Z.Family Bz (𝓦.D i).K (ρ.lk i k j).1.𝓕.HeckeRingScalarExtension, X.IsClassicalPointFamily (ρ.lk i k j).1.𝓕 ∧ X.HasMeasures ∧
    ∀ S, Iwasawa.mapCoeff _ (ρ.lk i k j).2.eW.toRingHom ((θ i k j).meas S) = X.meas false S 1 (toCl _ S)
end
def ForallKatzMeasures (P : ∀ (B : Base) (_ : Data B) (_ : Z.Base B.p) (𝓦 : FamilySystem B.p),
    (∀ i k j, System (𝓦.D i).K.toSubgroup (𝓦.X i k j).TW) → Prop) : Prop := FIn → SIn → K_ext → K_coord → CoefficientEnlargement → FamilyBaseChangeExistsUnique →
  ∀ (B : Base) (Δ : Data B) (Bz : Z.Base B.p), Bz.Fits → Z.OneFormMeasureTheorem Bz → Z.FamilyHasMeasures Bz → Z.KatzThetaProperties Bz →
  ∀ D₀ (𝓦 : FamilySystem B.p) (ρ : IsPadicFamilySystem (toReciprocityData Δ) D₀ 𝓦), 𝓦.Laws → ∀ θ, IsTheta ρ Bz θ → P B Δ Bz 𝓦 θ
def M_theta : Prop := ∀ (B : Base) (Δ : FamilySystemData B) (Bz : Z.Base B.p), Bz.Fits → Z.FamilyHasMeasures Bz →
  ∀ D₀ (𝓦 : FamilySystem B.p) (ρ : IsPadicFamilySystem Δ D₀ 𝓦), ∃ θ, IsTheta ρ Bz θ
def M_sys : Prop := ForallKatzMeasures fun _ _ _ 𝓦 θ => ∀ i k j, IsSys (𝓦.X i k j) (θ i k j)
def M_mc : Prop := ForallKatzMeasures fun _ Δ Bz 𝓦 θ => (∀ c (G : Ground Δ c), Nonempty (G.Model Bz)) →
  (∀ c (G : Ground Δ c) (M : G.Model Bz), M.Reciprocity) → ∀ i k, FamilyMeasureProperty (𝓦.Y i k) (𝓦.ρ i k) (θ i k _)
def KatzMeasureBaseChange : Prop := ForallKatzMeasures fun _ _ _ 𝓦 θ => ∀ i' i (h : 𝓦.le i' i) k j β, 𝓦.isBC h k j β → Z6 β (θ i' k _) (θ i k j)
def KatzMeasureCyclicExtension : Prop := ForallKatzMeasures fun B _ _ 𝓦 θ => ∀ i k j n (C : Cyc (𝓦.D i).F (B.p ^ n))
  (η : Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) z H, Tame z →
  𝓦.eul i k j z (η.comp (C.π.comp (Subgroup.inclusion (𝓦.D i).K_le_F))) H → Z7 (𝓦.X i k j) (θ i k j) C η z H
def FamilyModelsExist : Prop := ∀ {B : Base} {Bz : Z.Base B.p} {Δ : Data B}, Z.OneFormMeasureTheorem Bz → Z.FamilyHasMeasures Bz → Z.KatzThetaProperties Bz →
  (∀ c (G : Ground Δ c), Nonempty (G.Model Bz)) → (∀ c (G : Ground Δ c) (M : G.Model Bz), M.Reciprocity) →
  ∀ {c}, Δ.Large c → ∀ {G : Ground Δ c}, G.D.F = Δ.d9.F → ∀ M : G.Model Bz, R.FixedPrimes M.Y
def ReciprocityAssemblyFromLemmas : Prop := FIn → SIn → K_ext → K_coord → CoefficientEnlargement → FamilyBaseChangeExistsUnique → TopFive → MeasureSectionConclusions → CongruenceAlgebraLemma → DescentAlgebraLemma → GrunwaldWangSplitAboveP → CongruenceFromMeasures → DescentFromMeasures →
  M_theta → M_sys → M_mc → KatzMeasureBaseChange → KatzMeasureCyclicExtension → FamilyModelsExist
end ArtinGalois.ReciprocityTheoremAssembly
