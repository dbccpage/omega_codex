import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.ExactEulerProduct
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.InducedOftenGood
def BCExact : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArtinGalois.BaseChangeIntermediate.NearPar →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k → T.d < Tw.N →
  ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
    ∃ SK : RamanujanSelberg.RealIsobaricSum K, SK.Unitary ∧ ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK ∧
      letI := ArtinGalois.alg (hS.le1.trans hS.le2)
      ∀ (w : RamanujanSelberg.Pl K) (v : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}), w.under (𝓞 k) = v.1 → v.1 ∉ T.Sig →
        SK.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k))
def EntMatchB : Prop := BCExact → EntMatchE
end ArtinGalois.InducedOftenGood
