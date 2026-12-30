import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.Monomials
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section moments
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} [Z.μ.IsMulRightInvariant]
  [NeZero r] {Φ : ((PlaceCartanIndex Sg r → ℂ) → ℂ) → HS Z Sg →L[ℂ] HS Z Sg} {μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)}
  (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ)
include hS

theorem ae_map_mem_spectralCarrier (w : HS Z Sg) : ∀ᵐ y ∂(Measure.map (piD Sg) (μ w)), y ∈ SpectralCarrier Sg r := by
  refine (ae_map_iff (measurable_coordinateMap Sg).aemeasurable (show MeasurableSet {y : Dat k | y ∈ SpectralCarrier Sg r} from measurableSet_spectralCarrier)).2 ?_
  filter_upwards [good_ae hS w, box_ae hS w] with x hx hb
  exact piD_mem_Car Z Sg hx hb

theorem fin_map (w : HS Z Sg) : IsFiniteMeasure (Measure.map (piD Sg) (μ w)) := by
  have := (hS.2.1 w).1
  infer_instance

theorem F_int (w : HS Z Sg) (l l' : LocalElementWord k r) :
    AEStronglyMeasurable (fun y => evW l y * star (evW l' y)) (Measure.map (piD Sg) (μ w)) ∧
    Integrable (fun y => evW l y * star (evW l' y)) (Measure.map (piD Sg) (μ w)) := by
  have := fin_map hS w
  have hcar := ae_map_mem_spectralCarrier hS w
  have hcont : ContinuousOn (fun y => evW l y * star (evW l' y)) (SpectralCarrier Sg r) :=
    (continuousOn_evalHeckeWord_spectralCarrier Sg l).mul (continuousOn_evalHeckeWord_spectralCarrier Sg l').star
  obtain ⟨B, hB⟩ := (isCompact_spectralCarrier Sg).exists_bound_of_continuousOn hcont
  have haes : AEStronglyMeasurable (fun y => evW l y * star (evW l' y)) (Measure.map (piD Sg) (μ w)) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hcar]; exact hcont.aestronglyMeasurable measurableSet_spectralCarrier
  exact ⟨haes, Integrable.of_bound haes B (hcar.mono fun y hy => hB y hy)⟩

theorem moment_map_eq_integral_heckeWord (u : SphericalL2Submodule₂ Z Sg) {l l' : LocalElementWord k r} (hl : ∀ p ∈ l ++ l', p.1 ∉ Sg) :
    ∫ y, evW l y * star (evW l' y) ∂(Measure.map (piD Sg) (μ (toH Z Sg u))) =
      ∫ g in Z.D, hkW l u.1 g * star (hkW l' u.1 g) ∂Z.μ := by
  have h1 : ∀ p ∈ l, p.1 ∉ Sg := fun p hp => hl p (List.mem_append_left _ hp)
  have h2 : ∀ p ∈ l', p.1 ∉ Sg := fun p hp => hl p (List.mem_append_right _ hp)
  rw [integral_map (measurable_coordinateMap Sg).aemeasurable (F_int hS _ l l').1]
  have e : ∫ x, evW l (piD Sg x) * star (evW l' (piD Sg x)) ∂μ (toH Z Sg u) =
      ∫ x, star (mon Z Sg l' x) * mon Z Sg l x ∂μ (toH Z Sg u) := by
    refine integral_congr_ae ?_
    filter_upwards [good_ae hS (toH Z Sg u), box_ae hS (toH Z Sg u)] with x hx hb
    rw [evalHeckeWord_coordinateMap_eq_monomial Z Sg hx hb h1, evalHeckeWord_coordinateMap_eq_monomial Z Sg hx hb h2, mul_comm]
  rw [e, ← inner_Phi hS (boundedMeasurable_monomial Z Sg l') (boundedMeasurable_monomial Z Sg l), Φ_mon Z Sg hS h2, Φ_mon Z Sg hS h1, inner_toSphericalHilbert]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  show star (hkW l' u.1 g) * hkW l u.1 g = hkW l u.1 g * star (hkW l' u.1 g)
  ring

end moments
end ArtinGaloisProofs.HeckeSpectralMeasurePair
