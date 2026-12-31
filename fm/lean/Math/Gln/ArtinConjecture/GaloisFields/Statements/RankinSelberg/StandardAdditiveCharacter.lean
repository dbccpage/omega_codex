import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.FamilyConductorBounds
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par

def StdExC : Prop := ∀ (F : Fld) [NumberField F], ∃ (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (LocalCorrespondence.lf v)) (cD : RamanujanSelberg.Pl F → ℤ),
  StdPsi D ∧ (∀ v (n : ℤ), (∀ y : (LocalCorrespondence.lf v).K, ‖y‖ ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ n → (D v).ψ y = 1) ↔ n ≤ cD v) ∧
  (∀ v, 0 ≤ cD v) ∧ {v | cD v ≠ 0}.Finite

def BCCondBd : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Bv : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph Bv.φ → Bv.n = T.B.n →
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum Bv) (fun v m => starRingEnd ℂ (ArtinGalois.Pair.cuspFormDatum T.B v m)) →
  ∃ κ : ℝ, ∃ M₀ : ℕ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (SKp : Finset (RamanujanSelberg.Pl K)),
      Function.Injective c → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) →
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
        ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ v.under (𝓞 k) = w) →
      ∀ Φ, IsGeometricFrobeniusFamily Φ → (∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))) →
      ∑ i, (η i).n ≤ M₀ ∧ ∀ S : Finset (RamanujanSelberg.Pl K),
        ∏ i, ∏ v ∈ S, ((LocalCorrespondence.lf v).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v) ≤ κ * Tw.X e ^ (T.d * Module.finrank ℚ k)

def LocalEntirenessOfBaseChangeCond : Prop := StdExC → BCCondBd → ArtinGalois.FamilyConductorBounds.EntLocB

end ArtinGalois.FamilyConductorBounds
