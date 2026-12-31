import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.FixedDualForm
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.FamilyConductorBounds
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par

def EntMatchL2 : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∃ Bv : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph Bv.φ ∧ Bv.n = T.B.n ∧
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum Bv) (fun v m => starRingEnd ℂ (ArtinGalois.Pair.cuspFormDatum T.B v m)) ∧
    ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∃ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K)
      (SKp : Finset (RamanujanSelberg.Pl K)), Function.Injective c ∧ ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK ∧
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) ∧
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
        ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ v.under (𝓞 k) = w) ∧
      ∃ Φ, IsGeometricFrobeniusFamily Φ ∧ ∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))

def EntLocal2 : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Bv : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph Bv.φ → Bv.n = T.B.n →
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum Bv) (fun v m => starRingEnd ℂ (ArtinGalois.Pair.cuspFormDatum T.B v m)) →
  ∃ (Gs : Finset (Multiset ℂ)) (J₀ : ℕ) (ϑ κ : ℝ) (qmax : ℕ),
    IsAllowedGammaShifts Gs Tw.N (T.d * Module.finrank ℚ k) ∧ 0 < ϑ ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (SKp : Finset (RamanujanSelberg.Pl K)),
      Function.Injective c → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) →
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
        ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ v.under (𝓞 k) = w) →
      ∀ Φ, IsGeometricFrobeniusFamily Φ → (∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))) →
      (∃ (J : ℕ) (α : Fin J → ℂ) (qq : Fin J → ℕ), J ≤ J₀ ∧
        (∀ j, ∃ (p : ℕ) (l : ℕ), p.Prime ∧ 1 ≤ l ∧ qq j = p ^ l ∧
          ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
        (∀ j, qq j ≤ qmax) ∧ (∀ j, ‖α j‖ ≤ (qq j : ℝ) ^ (-ϑ)) ∧
        ∀ u : ℂ, 1 < u.re → ∏ i, ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u) =
          ∏ j, (1 - α j * (qq j : ℂ) ^ (-u))) ∧
      (∃ (D : ∀ v : RamanujanSelberg.Pl K, LocalCorrespondence.Ms (LocalCorrespondence.lf v)) (cD : RamanujanSelberg.Pl K → ℤ), StdPsi D ∧
        (∀ v (n : ℤ), (∀ y : (LocalCorrespondence.lf v).K, ‖y‖ ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ n → (D v).ψ y = 1) ↔ n ≤ cD v) ∧
        ∀ S : Finset (RamanujanSelberg.Pl K),
          1 ≤ ∏ i, ∏ v ∈ S, ((LocalCorrespondence.lf v).q : ℝ) ^ ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v) : ℤ) + (η i).n * cD v) ∧
          ∏ i, ∏ v ∈ S, ((LocalCorrespondence.lf v).q : ℝ) ^ ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v) : ℤ) + (η i).n * cD v) ≤
            κ * Tw.X e ^ (T.d * Module.finrank ℚ k)) ∧
      (∃ μ ∈ Gs, ∀ u : ℂ, 0 < u.re → ComplexGammaProduct μ u * ∏ i, invLFactorInfinite (η i) (1 / 2 + u) = 1) ∧
      (∀ i, ∃ η', Dual (η i) η') ∧
      (∀ i, Differentiable ℂ (invLFactorInfinite (η i)) ∧ ∀ v, Differentiable ℂ (fun s => ((η i).fin v).WeilDeligneLFactorInv (Φ v) s) ∧
        ∃ s, ((η i).fin v).WeilDeligneLFactorInv (Φ v) s ≠ 0)

def EntLocA : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Bv : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph Bv.φ → Bv.n = T.B.n →
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum Bv) (fun v m => starRingEnd ℂ (ArtinGalois.Pair.cuspFormDatum T.B v m)) →
  ∃ (J₀ : ℕ) (ϑ : ℝ) (qmax : ℕ), 0 < ϑ ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (SKp : Finset (RamanujanSelberg.Pl K)),
      Function.Injective c → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) →
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
        ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ v.under (𝓞 k) = w) →
      ∀ Φ, IsGeometricFrobeniusFamily Φ → (∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))) →
      ∃ (J : ℕ) (α : Fin J → ℂ) (qq : Fin J → ℕ), J ≤ J₀ ∧
        (∀ j, ∃ (p : ℕ) (l : ℕ), p.Prime ∧ 1 ≤ l ∧ qq j = p ^ l ∧
          ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
        (∀ j, qq j ≤ qmax) ∧ (∀ j, ‖α j‖ ≤ (qq j : ℝ) ^ (-ϑ)) ∧
        ∀ u : ℂ, 1 < u.re → ∏ i, ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u) =
          ∏ j, (1 - α j * (qq j : ℂ) ^ (-u))
def EntLocB : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Bv : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph Bv.φ → Bv.n = T.B.n →
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum Bv) (fun v m => starRingEnd ℂ (ArtinGalois.Pair.cuspFormDatum T.B v m)) →
  ∃ κ : ℝ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (SKp : Finset (RamanujanSelberg.Pl K)),
      Function.Injective c → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) →
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
        ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ v.under (𝓞 k) = w) →
      ∀ Φ, IsGeometricFrobeniusFamily Φ → (∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))) →
      ∃ (D : ∀ v : RamanujanSelberg.Pl K, LocalCorrespondence.Ms (LocalCorrespondence.lf v)) (cD : RamanujanSelberg.Pl K → ℤ), StdPsi D ∧
        (∀ v (n : ℤ), (∀ y : (LocalCorrespondence.lf v).K, ‖y‖ ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ n → (D v).ψ y = 1) ↔ n ≤ cD v) ∧
        ∀ S : Finset (RamanujanSelberg.Pl K),
          1 ≤ ∏ i, ∏ v ∈ S, ((LocalCorrespondence.lf v).q : ℝ) ^ ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v) : ℤ) + (η i).n * cD v) ∧
          ∏ i, ∏ v ∈ S, ((LocalCorrespondence.lf v).q : ℝ) ^ ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v) : ℤ) + (η i).n * cD v) ≤
            κ * Tw.X e ^ (T.d * Module.finrank ℚ k)
def EntLocC : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Bv : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph Bv.φ → Bv.n = T.B.n →
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum Bv) (fun v m => starRingEnd ℂ (ArtinGalois.Pair.cuspFormDatum T.B v m)) →
  ∃ Gs : Finset (Multiset ℂ), IsAllowedGammaShifts Gs Tw.N (T.d * Module.finrank ℚ k) ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (SKp : Finset (RamanujanSelberg.Pl K)),
      Function.Injective c → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) →
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
        ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ v.under (𝓞 k) = w) →
      ∀ Φ, IsGeometricFrobeniusFamily Φ → (∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))) →
      ∃ μ ∈ Gs, ∀ u : ℂ, 0 < u.re → ComplexGammaProduct μ u * ∏ i, invLFactorInfinite (η i) (1 / 2 + u) = 1
def EntLocD : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Bv : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph Bv.φ → Bv.n = T.B.n →
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum Bv) (fun v m => starRingEnd ℂ (ArtinGalois.Pair.cuspFormDatum T.B v m)) →
  ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (SKp : Finset (RamanujanSelberg.Pl K)),
      Function.Injective c → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) →
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
        ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ v.under (𝓞 k) = w) →
      ∀ Φ, IsGeometricFrobeniusFamily Φ → (∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))) →
      ∀ i, ∃ η', Dual (η i) η'
def EntLocE : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Bv : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph Bv.φ → Bv.n = T.B.n →
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum Bv) (fun v m => starRingEnd ℂ (ArtinGalois.Pair.cuspFormDatum T.B v m)) →
  ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (SKp : Finset (RamanujanSelberg.Pl K)),
      Function.Injective c → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) →
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
        ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ v.under (𝓞 k) = w) →
      ∀ Φ, IsGeometricFrobeniusFamily Φ → (∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))) →
      ∀ i, Differentiable ℂ (invLFactorInfinite (η i)) ∧ ∀ v, Differentiable ℂ (fun s => ((η i).fin v).WeilDeligneLFactorInv (Φ v) s) ∧
        ∃ s, ((η i).fin v).WeilDeligneLFactorInv (Φ v) s ≠ 0

def EntLocalJ : Prop := EntLocA → EntLocB → EntLocC → EntLocD → EntLocE → EntLocal2

def CompletedFEOfFixedDualMatch : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFunctionalEq → ArtinGalois.DualConjugateEpsilonShape.DualConj → ArtinGalois.DualConjugateEpsilonShape.EpsShape →
  EntMatchL2 → EntLocal2 → ArtinGalois.CompletedLFunctionEquation.CompletedFunctionalEquation
end ArtinGalois.FamilyConductorBounds
