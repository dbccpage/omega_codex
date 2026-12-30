import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalRankBound
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.RamifiedPlaceBounds

def RamifiedBaseChangeInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree ∧ ArtinGalois.LocalGlobalCompatibilityInputs.Main ∧ ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble ∧ ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound ∧ ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality ∧
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank ∧ ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma

def Bdd {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : Prop := V.N = 0 ∧ ∃ C : ℝ, ∀ w i j, ‖V.ρ w i j‖ ≤ C

def LocBdW : Prop := RamifiedBaseChangeInputs →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N → ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
  ∀ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, ArtinGalois.Aut.Sph (SK.f i).φ) → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  ∀ u : RamanujanSelberg.Pl K, (u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) →
  ∀ (m : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf u) m), ArtinGalois.Aut.IsobaricHasFiniteParameter r u SK V → Bdd V

def RamifiedConductorPartBound : Prop := RamifiedBaseChangeInputs →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N → ∃ κ : ℝ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
  ∀ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, ArtinGalois.Aut.Sph (SK.f i).φ) → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  ∀ (S : Finset (RamanujanSelberg.Pl K)), (∀ u ∈ S, u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) →
  ∀ (m : RamanujanSelberg.Pl K → ℕ) (V : ∀ u : RamanujanSelberg.Pl K, LocalCorrespondence.WD (LocalCorrespondence.lf u) (m u)), (∀ u ∈ S, ArtinGalois.Aut.IsobaricHasFiniteParameter r u SK (V u)) →
  ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (V u) ≤ κ * Tw.X e ^ Module.finrank k K

def MemCondW : Prop := RamifiedBaseChangeInputs →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N → ∀ M : ℕ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
  ∀ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, ArtinGalois.Aut.Sph (SK.f i).φ) → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  ∀ u : RamanujanSelberg.Pl K, u.under (𝓞 k) ∈ Tw.Sd → ∀ (i : Fin SK.r) (U : LocalCorrespondence.WD (LocalCorrespondence.lf u) (SK.f i).n),
  ArtinGalois.Aut.HasFiniteLocalParameter r u (SK.f i).φ U → M ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U
end ArtinGalois.RamifiedPlaceBounds
