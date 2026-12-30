import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.Basic
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.BrauerParameterFamilies
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)

def Layers (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (A : RamanujanSelberg.RealIsobaricSum F) : Prop :=
  ∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M →
    ∃ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM ∧ letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))

def TrOf (r : LocalCorrespondence.Rec) (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (A : RamanujanSelberg.RealIsobaricSum F) (u : RamanujanSelberg.Pl F) {m : ℕ}
    (X : LocalCorrespondence.WD (lf u) m) : Prop :=
  ∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M → ∀ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM →
    (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) → ∀ ψ : Fam M, OfSum r SM ψ →
    letI := ArtinGalois.alg hM; ∀ (w : RamanujanSelberg.Pl M) (e : LocalCorrespondence.Ext (lf u) (lf w)), w.asIdeal.under (𝓞 F) = u.asIdeal → e.Over →
      ∀ g' g, e.Im g' g → (ψ.fin w).tr g' = X.tr g

def UnrIn (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L) (u : RamanujanSelberg.Pl F) : Prop :=
  letI := ArtinGalois.alg h; ∀ P : RamanujanSelberg.Pl L, P.asIdeal.under (𝓞 F) = u.asIdeal → P.asIdeal.ramificationIdx (𝓞 F) = 1

def BrauerCore : Prop := AllL fun _ _ r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → Layers F L A →
  ∀ u : RamanujanSelberg.Pl F, UnrIn F L h u → ∀ φ : Fam F, OfSum r A φ → ∀ X : LocalCorrespondence.WD (lf u) φ.n, TrOf r F L A u X →
  ∀ μ : (lf u).W →* ℂˣ, IsOpen {w | μ w = 1} → mult (φ.fin u) μ = mult X μ

def LayerTr : Prop := AllL fun _ _ r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → Layers F L A →
  ∀ u : RamanujanSelberg.Pl F, UnrIn F L h u → ∀ m : ℕ, A.rank = m → ∃ X : LocalCorrespondence.WD (lf u) m, SmallF X ∧ TrOf r F L A u X

def LocFin : Prop := ∀ (x : LocalCorrespondence.LF) (m : ℕ) (χ : Fin m → LocalCorrespondence.WD x 1) (V X : LocalCorrespondence.WD x m), LocalCorrespondence.WD.IsSum χ 0 V →
  SmallF V → SmallF X → (∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1} → mult V μ = mult X μ) → V.Iso X

def SumParameterFiniteComponent : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ (S : RamanujanSelberg.RealIsobaricSum F) (φ : Fam F), (∀ i, Sph (S.f i).φ) →
  OfSum r S φ → ∀ v, IsobaricHasFiniteParameter r v S (φ.fin v) ∧ ∀ (m : ℕ) (V : LocalCorrespondence.WD (lf v) m), IsobaricHasFiniteParameter r v S V →
    ∃ h : φ.n = m, (h ▸ φ.fin v : LocalCorrespondence.WD (lf v) m).Iso V

def ParameterLemmaInFamilies : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → BrauerCore → LayerTr → LocFin → ArtinGalois.BrauerLocalParameter.ImSurj →
  SumParameterFiniteComponent → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
def BrauerCoreN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → BrauerCore
def LayerTrN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.CyclicTraceCompatibility.CycTr → LayerTr
def SumParameterComponentOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → SumParameterFiniteComponent
end ArtinGalois.BrauerParameterFamilies
