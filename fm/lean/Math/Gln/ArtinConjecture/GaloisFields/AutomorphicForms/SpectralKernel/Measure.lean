import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.WhittakerDensities
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.CompactOpenIndicators
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.CountableDensities
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.SpectralMeasureCombination
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureMeasurability
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.ExistsSpectralDensities := by
  intro hSM k _ _ r Z hr
  obtain ⟨j, C, hj⟩ := hSM k r Z hr
  refine ⟨j, fun Sg T h₀ hH => ?_⟩
  obtain ⟨-, hUnr, hh₀, -, hHyp, -⟩ := hH
  have hmeasf : ∀ O : Set (GT T r), IsOpen O → Measurable fun g : RamanujanSelberg.G k r => h₀ g * ind O (prT T g) :=
    fun O hO => hh₀.mul ((measurable_const.indicator ((hO.preimage (continuous_projectionToPlaces₂ T)).measurableSet)) :
      Measurable ((prT T ⁻¹' O).indicator fun _ => (1 : ℂ)))
  have hex : ∀ e ∈ ind '' {O : Set (GT T r) | IsOpen O ∧ IsCompact O}, ∃ ν d,
      Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * e (prT T g)) ν d ∧ IsFiniteMeasure ν ∧ Measurable d ∧ (∀ x, ‖d x‖ ≤ 1) ∧
      ∀ᵐ x ∂ν, ∃ S, IsDatumOfIsobaricSum Sg r S x := by
    rintro _ ⟨O, hO, rfl⟩
    obtain ⟨L, B, hL, hB, hInH, hLev, hSob, -⟩ := hHyp (ind O) (ind_lc hO).1 (ind_lc hO).2
    obtain ⟨⟨ν, d, hIs, -⟩, -⟩ := hj Sg _ L B hUnr hInH hL hLev hB hSob
    exact ⟨ν, d, hIs, hIs.1, hIs.2.1, hIs.2.2.1, hIs.2.2.2.1⟩
  obtain ⟨ν₀, K, hfin, hKm, hQ, hInt⟩ := assemble (X := Dat k) (Y := GT T r)
    (fun h => IsLocallyConstant h ∧ HasCompactSupport h) (ind '' {O : Set (GT T r) | IsOpen O ∧ IsCompact O})
    (co_countable.image _) (fun x => ∃ S, IsDatumOfIsobaricSum Sg r S x)
    (fun h ν d => Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν d)
    (by rintro _ ⟨O, hO, rfl⟩; exact ind_lc hO)
    (fun h hh => lc_span h hh.1 hh.2) hex (by
      intro h hh ι u e a hes hsum νf df hR ν d hRh F hF hFb
      have hO : ∀ i ∈ u, ∃ O : Set (GT T r), (IsOpen O ∧ IsCompact O) ∧ ind O = e i := fun i hi => hes i hi
      have hlc : ∀ i ∈ u, IsLocallyConstant (e i) ∧ HasCompactSupport (e i) := fun i hi => by
        obtain ⟨O, hO', he⟩ := hO i hi; rw [← he]; exact ind_lc hO'
      have hmi : ∀ i ∈ u, Measurable fun g : RamanujanSelberg.G k r => h₀ g * e i (prT T g) := fun i hi => by
        obtain ⟨O, hO', he⟩ := hO i hi; rw [← he]; exact hmeasf O hO'.1
      let w : ι → RamanujanSelberg.G k r → ℂ := fun i => Z.P fun g => h₀ g * e i (prT T g)
      have hgood : ∀ i ∈ u, Good (w i) := fun i hi => by
        obtain ⟨L, B, -, -, hInH, -⟩ := hHyp (e i) (hlc i hi).1 (hlc i hi).2
        exact ⟨hInH.1, hInH.2.1⟩
      have hPw : (Z.P fun g => h₀ g * h (prT T g)) = fun g => ∑ i ∈ u, a i * w i g := by
        have e1 : (fun g => h₀ g * h (prT T g)) = fun g => ∑ i ∈ u, a i * (h₀ g * e i (prT T g)) := by
          funext g
          rw [hsum, Finset.sum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
        rw [e1]
        exact P_lin Z u a _ hmi
          (fun i hi g v => ((hHyp (e i) (hlc i hi).1 (hlc i hi).2).choose_spec.choose_spec.2.2.2.2.2 g).2 v)
          (fun i hi g => ((hHyp (e i) (hlc i hi).1 (hlc i hi).2).choose_spec.choose_spec.2.2.2.2.2 g).1)
      obtain ⟨ν', d', hSM', hF'⟩ := spectralMeasure_finite_combination Z Sg u a w hgood νf df (fun i hi => (hR i hi).1)
      obtain ⟨L, B, hL, hB, hInH, hLev, hSob, -⟩ := hHyp h hh.1 hh.2
      have huniq := (hj Sg _ L B hUnr hInH hL hLev hB hSob).2 ν d ν' d' hRh (hPw ▸ hSM') F hF hFb
      rw [huniq, hF' F hF hFb])
  exact ⟨ν₀, K, hfin, fun h hl hc => hKm h ⟨hl, hc⟩, hQ, fun h hl hc ν d hR =>
    ⟨(hInt h ⟨hl, hc⟩ ν d hR).1, fun F hF => (hInt h ⟨hl, hc⟩ ν d hR).2 F hF.1 hF.2⟩⟩

end ArtinGaloisProofs.SpectralMeasureMeasurability

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.existsSpectralDensitiesClaim_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.ExistsSpectralDensitiesClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.ExistsSpectralDensitiesClaim
  exact ArtinGaloisProofs.SpectralMeasureMeasurability.main
