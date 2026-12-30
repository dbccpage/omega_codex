import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.LocalFactorProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.PlacesAbove
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par Matrix

def LocEig : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Bv : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph Bv.φ → Bv.n = T.B.n →
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum Bv) (fun v m => starRingEnd ℂ (ArtinGalois.Pair.cuspFormDatum T.B v m)) →
  ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (SKp : Finset (RamanujanSelberg.Pl K)),
      Function.Injective c → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) →
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
        ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ v.under (𝓞 k) = w) →
      ∀ Φ : ∀ v : RamanujanSelberg.Pl K, (LocalCorrespondence.lf v).W, IsGeometricFrobeniusFamily Φ →
      ∀ i, ∀ v ∈ SKp, ∀ (l : ℂ) (y : Fin (η i).n → ℂ), y ∈ ((η i).fin v).inertiaInvariantsKerMonodromy → y ≠ 0 →
        ((η i).fin v).ρ (Φ v) *ᵥ y = l • y → ‖l‖ ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ ((1 : ℝ) / 2 - ϑ)

theorem prod_map_sum {ι β : Type} (s : Finset ι) (mm : ι → Multiset β) (g : β → ℂ) :
    ((∑ i ∈ s, mm i).map g).prod = ∏ i ∈ s, ((mm i).map g).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert ha]

theorem list_prod_fin {β : Type} (L : List β) (g : β → ℂ) :
    ∏ j : Fin L.length, g (L.get j) = (L.map g).prod := by
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_get <;> simp

end ArtinGaloisProofs.entLocA
