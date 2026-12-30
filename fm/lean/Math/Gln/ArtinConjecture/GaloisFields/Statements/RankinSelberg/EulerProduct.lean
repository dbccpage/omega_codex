import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGalois.EntirenessBoundedConductor
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par
def IsBC {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) {S : Finset (RamanujanSelberg.Pl k)}
    (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) (SK : RamanujanSelberg.RealIsobaricSum K) : Prop :=
  letI := ArtinGalois.alg hkK
  ∀ᶠ w in cofinite, ∀ v : {w : RamanujanSelberg.Pl k // w ∉ S}, w.under (𝓞 k) = v.1 →
    SK.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k))

def EntMatch : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∃ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (g : Fin m → RamanujanSelberg.Form K) (η : Fin m → Fam K)
      (SKp : Finset (RamanujanSelberg.Pl K)), IsBC (hS.le1.trans hS.le2) t SK ∧
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.Aut.Sph (g i).φ ∧ (g i).n = T.B.n ∧
        ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) (g i) (η i)) ∧
      ∃ Φ, IsGeometricFrobeniusFamily Φ ∧ ∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))

def EntRank : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t → ∀ SK : RamanujanSelberg.RealIsobaricSum K, IsBC (hS.le1.trans hS.le2) t SK →
    ∀ (j : Fin SK.r) (g : RamanujanSelberg.Form K), ArtinGalois.Aut.Sph g.φ → g.n = T.B.n → ∀ y : ℝ, ¬ ArtinGalois.AutomorphicAnalyticInputs.Tw (SK.f j) g y
def EntirenessOfEulerMatchRank : Prop := EntMatch → EntRank → ArtinGalois.InducedOftenGood.EntirenessOfAnalyticInputs
end ArtinGalois.EntirenessBoundedConductor
