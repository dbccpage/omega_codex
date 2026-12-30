import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.BorelLift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.Localisation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralLiftPlaceIndependence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis (zeroCoordsAtPlaces)

theorem liftB_holds : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB
  intro tr np trm fo xm sma k _ _ r
  refine ⟨(r.factorial : ℝ) ^ 2, fun Sg m π S x hm hx F hF => ?_⟩
  refine (lift_bound tr fo Sg π F 1 hF x).trans ?_
  rw [mul_one]
  gcongr

theorem liftIntegralIndepOfPlaces_of (hLoc : ArtinGalois.AutomorphicHeckeAnalysis.LiftLocalisationStrongMultiplicityOne) (hBor : ArtinGalois.AutomorphicHeckeAnalysis.LiftAgreesWithBorel) (tw : ArtinGalois.PW.TwNorm) : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces
  intro tr np trm fo xm sma k _ _ r Z hr
  obtain ⟨j, C, hj⟩ := sma k r Z hr
  refine ⟨j, fun Sg Sg' w L B ν ν' d d' hu hu' hi hi' hL hLev hB hSob hs hs' m π F hF hFb => ?_⟩
  have h1 : Sg ⊆ Sg ∪ Sg' := Finset.subset_union_left
  have h2 : Sg' ⊆ Sg ∪ Sg' := Finset.subset_union_right
  obtain ⟨ν₁, d₁, hs₁, hint₁⟩ := push_isWhittakerSpectralMeasure Z h1 (xm k r Sg).1 (zeroCoordsAtPlaces_injOn tr h1 r) hs
  obtain ⟨ν₂, d₂, hs₂, hint₂⟩ := push_isWhittakerSpectralMeasure Z h2 (xm k r Sg').1 (zeroCoordsAtPlaces_injOn tr h2 r) hs'
  obtain ⟨G, hGm, hG⟩ := hBor tr fo xm k r (Sg ∪ Sg') m π F hF
  obtain ⟨M, hM⟩ := hFb
  set K : ℝ := (m.factorial : ℝ) ^ 2 * M with hK
  set G' : Dat k → ℂ := fun y => if ‖G y‖ ≤ K then G y else 0 with hG'
  have hG'm : Measurable G' := Measurable.ite (measurableSet_le hGm.norm measurable_const) hGm measurable_const
  have hG'b : ∃ M', ∀ y, ‖G' y‖ ≤ M' := ⟨max K 0, fun y => by
    simp only [hG']; split_ifs with hy
    · exact hy.trans (le_max_left _ _)
    · simp⟩
  have hU := (hj (Sg ∪ Sg') w L B (unr_mono Z h1 hu) (inH_mono Z h1 hi) hL hLev hB hSob).2 ν₁ d₁ ν₂ d₂ hs₁ hs₂ G'
    hG'm hG'b
  have side : ∀ (T : Finset (RamanujanSelberg.Pl k)) (hT : T ⊆ Sg ∪ Sg') (μ : Measure (Dat k)) (e : Dat k → ℂ),
      (∀ᵐ x ∂μ, ∃ S, IsDatumOfIsobaricSum T r S x) → ∫ x, lift T π F x * e x ∂μ = ∫ x, G' (zeroCoordsAtPlaces (Sg ∪ Sg') x) * e x ∂μ := by
    intro T hT μ e hae
    refine integral_congr_ae (hae.mono fun x ⟨S, hx⟩ => ?_)
    have e1 : lift T π F x = lift (Sg ∪ Sg') π F (zeroCoordsAtPlaces (Sg ∪ Sg') x) := hLoc tr np fo tw k r T _ S x m π F hT hx
    have e2 : G (zeroCoordsAtPlaces (Sg ∪ Sg') x) = lift (Sg ∪ Sg') π F (zeroCoordsAtPlaces (Sg ∪ Sg') x) := hG S _ (isX_zeroCoordsAtPlaces hT hx)
    have e3 : ‖G (zeroCoordsAtPlaces (Sg ∪ Sg') x)‖ ≤ K := by rw [e2]; exact lift_bound tr fo _ π F M hM _
    simp only [hG', if_pos e3, e2, e1]
  rw [side Sg h1 ν d hs.2.2.2.1, side Sg' h2 ν' d' hs'.2.2.2.1, ← hint₁, ← hint₂, hU]

theorem lift_integral_independent_of_places (hLoc : ArtinGalois.AutomorphicHeckeAnalysis.LiftLocalisationStrongMultiplicityOne) (hBor : ArtinGalois.AutomorphicHeckeAnalysis.LiftAgreesWithBorel) : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.XSg := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.XSg
  intro tw
  exact ⟨liftIntegralIndepOfPlaces_of hLoc hBor tw, liftB_holds⟩

end ArtinGaloisProofs.SpectralLiftPlaceIndependence

theorem ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.xSg_holds : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.XSg :=
  ArtinGaloisProofs.SpectralLiftPlaceIndependence.lift_integral_independent_of_places ArtinGaloisProofs.SpectralLiftPlaceIndependence.kSgLoc ArtinGaloisProofs.SpectralLiftPlaceIndependence.kSgBor
