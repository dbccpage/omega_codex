import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.Families
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedCharacter
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open LocalCorrespondence (lf)

def Sim (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) {x : LocalCorrespondence.LF} {n : ℕ} (U V : LocalCorrespondence.WD x n) : Prop :=
  ∀ (D : LocalCorrespondence.Ms x) (Φ : x.W) (χ : x.Kˣ →* ℂˣ) (U₁ U₁' V₁ V₁' : LocalCorrespondence.WD x n), Continuous χ → LocalCorrespondence.LF.deg Φ = -1 →
    TwBy a U χ U₁ → U₁.IsDual U₁' → TwBy a V χ V₁ → V₁.IsDual V₁' →
    ∀ s, U₁.eps ε Φ D.ψ s * U₁.WeilDeligneLFactorInv Φ s * V₁'.WeilDeligneLFactorInv Φ (1 - s) = V₁.eps ε Φ D.ψ s * V₁.WeilDeligneLFactorInv Φ s * U₁'.WeilDeligneLFactorInv Φ (1 - s)

def CycSim : Prop := AllL fun a ε r => ArtinGalois.Pair.AllExt fun F K _ _ _ _ _ => IsGalois F K →
  (Module.finrank F K).Prime → ∀ (S : RamanujanSelberg.RealIsobaricSum F) (S' : RamanujanSelberg.RealIsobaricSum K), IsSum S → IsSum S' → EqAtAlmostAllPlaces (isobaricSumDatum S') (res K (isobaricSumDatum S)) →
  ∀ (φ : Fam F) (θ X : Fam K), OfSum r S φ → Res φ θ → OfSum r S' X →
  ∀ w : RamanujanSelberg.Pl K, w.asIdeal.ramificationIdx (𝓞 F) = 1 → ∃ h : X.n = θ.n, Sim a ε (h ▸ X.fin w : LocalCorrespondence.WD (lf w) θ.n) (θ.fin w)

def SimOf (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (A : RamanujanSelberg.RealIsobaricSum F)
    (u : RamanujanSelberg.Pl F) {m : ℕ} (X : LocalCorrespondence.WD (lf u) m) : Prop :=
  ∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M → ∀ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM →
    (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) → ∀ ψ : Fam M, OfSum r SM ψ →
    letI := ArtinGalois.alg hM; ∀ (w : RamanujanSelberg.Pl M) (e : LocalCorrespondence.Ext (lf u) (lf w)), w.asIdeal.under (𝓞 F) = u.asIdeal → e.Over →
      ∀ U : LocalCorrespondence.WD (lf w) m, LocalCorrespondence.WD.IsRes e X U → ∃ h : ψ.n = m, Sim a ε (h ▸ ψ.fin w : LocalCorrespondence.WD (lf w) m) U

def BrauerCore : Prop := AllL fun a ε r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → ArtinGalois.BrauerParameterFamilies.Layers F L A →
  ∀ u : RamanujanSelberg.Pl F, ArtinGalois.BrauerParameterFamilies.UnrIn F L h u → ∀ φ : Fam F, OfSum r A φ → ∀ X : LocalCorrespondence.WD (lf u) φ.n, SimOf a ε r F L A u X →
  ∀ μ : (lf u).W →* ℂˣ, IsOpen {w | μ w = 1} → mult (φ.fin u) μ = mult X μ

def LayerSim : Prop := AllL fun a ε r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → ArtinGalois.BrauerParameterFamilies.Layers F L A →
  ∀ u : RamanujanSelberg.Pl F, ArtinGalois.BrauerParameterFamilies.UnrIn F L h u → ∀ m : ℕ, A.rank = m → ∃ X : LocalCorrespondence.WD (lf u) m, SmallF X ∧ SimOf a ε r F L A u X

def ParameterLemmaUpToGammaEquiv : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → BrauerCore → LayerSim → ArtinGalois.BrauerParameterFamilies.LocFin →
  ArtinGalois.BrauerLocalParameter.ImSurj → ArtinGalois.BrauerParameterFamilies.SumParameterFiniteComponent → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
def BrauerCoreN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → ArtinGalois.BaseChangeIntermediate.FunSum →
  ArtinGalois.BaseChangeIntermediate.BrauerD → ArtinGalois.InducedFamilyCharacter.IndTr → BrauerCore
def LayerSimN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → CycSim → LayerSim
def CycSimN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → CycSim
end ArtinGalois.AutomorphicHeckeAnalysis
