import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.TraceForm
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.CyclicRestriction
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CharacterMultiplicity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open LocalCorrespondence (lf)

def CycMult : Prop := AllL fun _ _ r => ArtinGalois.Pair.AllExt fun F K _ _ _ _ _ => IsGalois F K →
  (Module.finrank F K).Prime → ∀ (S : RamanujanSelberg.RealIsobaricSum F) (S' : RamanujanSelberg.RealIsobaricSum K), IsSum S → IsSum S' → EqAtAlmostAllPlaces (isobaricSumDatum S') (res K (isobaricSumDatum S)) →
  ∀ (φ : Fam F) (θ X : Fam K), OfSum r S φ → Res φ θ → OfSum r S' X →
  ∀ w : RamanujanSelberg.Pl K, w.asIdeal.ramificationIdx (𝓞 F) = 1 → ∃ h : X.n = θ.n, ∀ μ : (lf w).W →* ℂˣ, IsOpen {g | μ g = 1} →
    mult (h ▸ X.fin w : LocalCorrespondence.WD (lf w) θ.n) μ = mult (θ.fin w) μ

def ResMult : Prop := ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y) (n : ℕ) (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD y n), LocalCorrespondence.WD.IsRes e V U →
  (∀ g h : x.W, ∃ g' : y.W, e.Im g' (g * h * g⁻¹ * h⁻¹)) →
  ∀ (μ : x.W →* ℂˣ) (μ' : y.W →* ℂˣ), IsOpen {g | μ g = 1} → (∀ g' g, e.Im g' g → μ' g' = μ g) →
    mult U μ' = ∑ᶠ α ∈ {α : x.W →* ℂˣ | IsOpen {g | α g = 1} ∧ ∀ g' g, e.Im g' g → α g = 1}, mult V (μ * α)

def MultOf (r : LocalCorrespondence.Rec) (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (A : RamanujanSelberg.RealIsobaricSum F) (u : RamanujanSelberg.Pl F) {m : ℕ}
    (X : LocalCorrespondence.WD (lf u) m) : Prop :=
  ∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M → ∀ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM →
    (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) → ∀ ψ : Fam M, OfSum r SM ψ →
    letI := ArtinGalois.alg hM; ∀ (w : RamanujanSelberg.Pl M) (e : LocalCorrespondence.Ext (lf u) (lf w)), w.asIdeal.under (𝓞 F) = u.asIdeal → e.Over →
      ∀ U : LocalCorrespondence.WD (lf w) m, LocalCorrespondence.WD.IsRes e X U → ∃ h : ψ.n = m, ∀ (μ : (lf u).W →* ℂˣ) (μ' : (lf w).W →* ℂˣ),
        IsOpen {g | μ g = 1} → (∀ g' g, e.Im g' g → μ' g' = μ g) →
          mult (h ▸ ψ.fin w : LocalCorrespondence.WD (lf w) m) μ' = mult U μ'

def BrauerCoreM : Prop := AllL fun _ _ r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → ArtinGalois.BrauerParameterFamilies.Layers F L A →
  ∀ u : RamanujanSelberg.Pl F, ArtinGalois.BrauerParameterFamilies.UnrIn F L h u → ∀ φ : Fam F, OfSum r A φ → ∀ X : LocalCorrespondence.WD (lf u) φ.n, MultOf r F L A u X →
  ∀ μ : (lf u).W →* ℂˣ, IsOpen {w | μ w = 1} → mult (φ.fin u) μ = mult X μ

def LayerMult : Prop := AllL fun _ _ r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → ArtinGalois.BrauerParameterFamilies.Layers F L A →
  ∀ u : RamanujanSelberg.Pl F, ArtinGalois.BrauerParameterFamilies.UnrIn F L h u → ∀ m : ℕ, A.rank = m → ∃ X : LocalCorrespondence.WD (lf u) m, SmallF X ∧ MultOf r F L A u X

def CycMultN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → ArtinGalois.CyclicTraceRestriction.FunRes → CycMult
def BrauerMultiplicityCore : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → ArtinGalois.BaseChangeIntermediate.FunSum →
  ArtinGalois.BaseChangeIntermediate.BrauerD → ArtinGalois.InducedFamilyCharacter.IndTr → ArtinGalois.DeligneLocalConstants.Loc → ResMult → BrauerCoreM
def LayerMultN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → CycMult → ResMult → LayerMult
def BrauerLemmaOfMultiplicities : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → BrauerCoreM → LayerMult → ArtinGalois.AutomorphicHeckeAnalysis.LocFinF →
  ArtinGalois.BrauerLocalParameter.ImSurj → ArtinGalois.BrauerParameterFamilies.SumParameterFiniteComponent → ResMult → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
end ArtinGalois.CharacterMultiplicity
