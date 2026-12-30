import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.TraceCompatibility
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.BrauerLocalParameter
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def BrauerCore : Prop := AllL fun _ _ r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A →
  (∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M →
    ∃ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM ∧ letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) →
  ∀ u : RamanujanSelberg.Pl F, (letI := ArtinGalois.alg h; ∀ P : RamanujanSelberg.Pl L, P.asIdeal.under (𝓞 F) = u.asIdeal →
    P.asIdeal.ramificationIdx (𝓞 F) = 1) →
  ∀ (m : ℕ) (V X : LocalCorrespondence.WD (lf u) m), IsobaricHasFiniteParameter r u A V →
  (∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M → ∀ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM →
    (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) →
    letI := ArtinGalois.alg hM; ∀ (w : RamanujanSelberg.Pl M) (e : LocalCorrespondence.Ext (lf u) (lf w)), w.asIdeal.under (𝓞 F) = u.asIdeal → e.Over →
      ∀ U : LocalCorrespondence.WD (lf w) m, IsobaricHasFiniteParameter r w SM U → ∀ g' g, e.Im g' g → U.tr g' = X.tr g) →
  ∀ μ : (lf u).W →* ℂˣ, IsOpen {w | μ w = 1} → mult V μ = mult X μ

def LocFin : Prop := ∀ (x : LocalCorrespondence.LF) (m : ℕ) (χ : Fin m → LocalCorrespondence.WD x 1) (V X : LocalCorrespondence.WD x m), LocalCorrespondence.WD.IsSum χ 0 V →
  SmallF V → SmallF X → (∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1} → mult V μ = mult X μ) → V.Iso X

def LayerTr : Prop := AllL fun _ _ r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A →
  (∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M →
    ∃ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM ∧ letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) →
  ∀ u : RamanujanSelberg.Pl F, (letI := ArtinGalois.alg h; ∀ P : RamanujanSelberg.Pl L, P.asIdeal.under (𝓞 F) = u.asIdeal →
    P.asIdeal.ramificationIdx (𝓞 F) = 1) →
  ∀ (m : ℕ), (∃ V : LocalCorrespondence.WD (lf u) m, IsobaricHasFiniteParameter r u A V) → ∃ X : LocalCorrespondence.WD (lf u) m, SmallF X ∧
  (∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M → ∀ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM →
    (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) →
    letI := ArtinGalois.alg hM; ∀ (w : RamanujanSelberg.Pl M) (e : LocalCorrespondence.Ext (lf u) (lf w)), w.asIdeal.under (𝓞 F) = u.asIdeal → e.Over →
      ∀ U : LocalCorrespondence.WD (lf w) m, IsobaricHasFiniteParameter r w SM U → ∀ g' g, e.Im g' g → U.tr g' = X.tr g)

def ImSurj : Prop := ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y) (w' : y.W), ∃ w, e.Im w' w
def ParameterLemmaOfLayerTrace : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → BrauerCore → LayerTr → LocFin → ImSurj → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
def BrauerCoreN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → BrauerCore
def LayerTrN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.CyclicTraceCompatibility.CycTr → LayerTr
end ArtinGalois.BrauerLocalParameter
