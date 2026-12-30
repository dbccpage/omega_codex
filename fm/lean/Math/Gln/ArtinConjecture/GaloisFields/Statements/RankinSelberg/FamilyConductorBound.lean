import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Entireness
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.FamilyConductorBounds
def CondWF : Prop := ArtinGalois.RamifiedPlaceBounds.RamifiedBaseChangeInputs →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  ∃ κ : ℝ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
  ∀ SK : RamanujanSelberg.RealIsobaricSum K, ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
  ∀ (m : ℕ) (c : Fin m → Fin SK.r) (φ : Fin m → ArtinGalois.Par.Fam K), Function.Injective c →
  (∀ i, ArtinGalois.Par.OfForm r (SK.f (c i)) (φ i)) → ∀ S : Finset (RamanujanSelberg.Pl K),
  ∏ i, ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u) ≤ κ * Tw.X e ^ Module.finrank k K
def FixCondF : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (F : Type) [Field F] [NumberField F] (g : RamanujanSelberg.Form F), ArtinGalois.Aut.Sph g.φ → ∃ C : ℝ,
  ∀ ψ ψ' : ArtinGalois.Par.Fam F, ArtinGalois.Par.OfForm r g ψ → ArtinGalois.Par.Dual ψ ψ' → ∀ S : Finset (RamanujanSelberg.Pl F),
  ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ'.fin u) ≤ C
def BCCondBdF : Prop := CondWF → FixCondF → BCCondBd
def FamilyConductorBoundOfInputs : Prop := ArtinGalois.RamifiedPlaceBounds.RamifiedConductorPartBound → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆ → ArtinGalois.AutomorphicAnalyticInputs.Tree → CondWF
def FixedFormConductorOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → FixCondF
end ArtinGalois.FamilyConductorBounds
