import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.IntegralSplitting
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.LocalTranslate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.WhittakerCoefficientLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.SpectralMeasureCombination
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)

theorem ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.nRightAvg_holds : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.NRightAvg := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.NRightAvg ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.RightAvg
  intro uniformSliceProperty k _ _ r Z hr
  obtain ⟨j, C, hS⟩ := uniformSliceProperty k r Z hr
  refine ⟨j, ?_⟩
  intro Sg T h₀ w V₀ P0 ψ0 μ0 h hT hUnr hh₀m hh₀ hPc hHaar hlc hcs hκ hyp ν d ν' d' hSM hSM' F hF
  have : BorelSpace ((lf w.1).G r) := ⟨rfl⟩
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have : IsProbabilityMeasure μ0 := hHaar.1
  obtain ⟨L, B, hL, hB, hInH, hLev, hSob, -⟩ := hyp h hlc hcs
  let Φ : (lf w.1).G r → GT T r → ℂ := fun p y => h (y * Pi.mulSingle w p)
  obtain ⟨V, hV1, hV⟩ := ArtinGaloisProofs.RightAveraging.unif_lc h hlc hcs
  let ms : (lf w.1).G r → GT T r := fun p => Pi.mulSingle w p
  have hms : Continuous ms := continuous_mulSingle (A := fun w' : T => GL (Fin r) (w'.1.adicCompletion k)) w
  let N : Set ((lf w.1).G r) := ms ⁻¹' V
  have hN1 : N ∈ 𝓝 (1 : (lf w.1).G r) :=
    hms.continuousAt.preimage_mem_nhds (by simpa [ms] using hV1)
  have hN : ∀ p, ∀ x ∈ N, Φ (p * x) = Φ p := fun p x hx => by
    funext y
    show h (y * Pi.mulSingle w (p * x)) = h (y * Pi.mulSingle w p)
    rw [Pi.mulSingle_mul, ← mul_assoc]; exact hV _ _ hx
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.RightAveraging.fin_cover Φ hN1 hN hPc.1
  let I : Finset (GT T r → ℂ) := t.image Φ
  have hm : ∀ φ ∈ I, MeasurableSet (Φ ⁻¹' {φ}) := fun φ _ =>
    (ArtinGaloisProofs.RightAveraging.fib_open Φ hN1 hN φ).measurableSet
  have haeMemParabolic : ∀ᵐ p ∂μ0, p ∈ (P0 : Set ((lf w.1).G r)) := mem_ae_iff.2 hHaar.2.1
  have hcov : ∀ᵐ p ∂μ0, Φ p ∈ I := by
    filter_upwards [haeMemParabolic] with p hp
    obtain ⟨q, hq, e⟩ := ht p hp
    exact Finset.mem_image.2 ⟨q, hq, e.symm⟩
  have hIlc : ∀ φ ∈ I, IsLocallyConstant φ ∧ HasCompactSupport φ := fun φ hφ => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hφ
    exact ArtinGaloisProofs.SpectralMeasureRelations.lc_right T w q hlc hcs
  have hpsi : ∀ᵐ p ∂μ0, ‖(ψ0 p)⁻¹‖ = 1 := by
    filter_upwards [haeMemParabolic] with p hp
    rw [norm_inv, hPc.2.2.2.2.2.2.1 p hp, inv_one]
  have hψm : Measurable fun p => (ψ0 p)⁻¹ := hPc.2.2.2.2.1.measurable.inv
  obtain ⟨M, hM⟩ := hlc.continuous.bounded_above_of_compact_support hcs
  have hint : ∀ y : GT T r, Integrable (fun p => (ψ0 p)⁻¹ * h (y * Pi.mulSingle w p)) μ0 := fun y => by
    refine Integrable.of_bound (C := M) ?_ ?_
    · exact (hψm.mul (hlc.continuous.comp (continuous_const.mul hms)).measurable).aestronglyMeasurable
    · filter_upwards [hpsi] with p hp
      rw [norm_mul, hp, one_mul]; exact hM _
  let c : (GT T r → ℂ) → ℂ := fun φ => ∫ p in Φ ⁻¹' {φ}, (ψ0 p)⁻¹ ∂μ0
  have hdec : ∀ y : GT T r, (∫ p, (ψ0 p)⁻¹ * h (Function.update y w (y w * p)) ∂μ0) = ∑ φ ∈ I, c φ * φ y := by
    intro y
    have e0 : ∀ p : (lf w.1).G r, Function.update y w (y w * p) = y * Pi.mulSingle w p := fun p =>
      ArtinGaloisProofs.RightAveraging.upd w y p
    simp_rw [e0]
    rw [ArtinGaloisProofs.RightAveraging.int_split μ0 Φ I hm hcov _ (hint y)]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    rw [setIntegral_congr_fun (hm φ hφ) (g := fun p => (ψ0 p)⁻¹ * φ y) (fun p hp => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp; rw [← hp])]
    exact integral_mul_const _ _
  let fφ : (GT T r → ℂ) → RamanujanSelberg.G k r → ℂ := fun φ g => h₀ g * φ (prT T g)
  have hw' : (Z.P fun g => h₀ g * (fun y : GT T r => ∫ p, (ψ0 p)⁻¹ * h (Function.update y w (y w * p)) ∂μ0) (prT T g)) =
      fun g => ∑ φ ∈ I, c φ * Z.P (fφ φ) g := by
    rw [← ArtinGaloisProofs.SpectralMeasureMeasurability.P_lin Z I c fφ ?_ ?_ ?_]
    · congr 1; funext g
      simp only [hdec, Finset.mul_sum, fφ]
      exact Finset.sum_congr rfl fun φ _ => by ring
    · intro φ hφ
      exact hh₀m.mul ((hIlc φ hφ).1.continuous.comp (ArtinGaloisProofs.SpectralMeasureMeasurability.continuous_projectionToPlaces₂ T)).measurable
    · intro φ hφ g v
      obtain ⟨-, -, -, -, -, -, -, hi⟩ := hyp φ (hIlc φ hφ).1 (hIlc φ hφ).2
      exact (hi g).2 v
    · intro φ hφ g
      obtain ⟨-, -, -, -, -, -, -, hi⟩ := hyp φ (hIlc φ hφ).1 (hIlc φ hφ).2
      exact (hi g).1
  have hgood : ∀ φ ∈ I, ArtinGaloisProofs.SpectralMeasureMeasurability.Good (Z.P (fφ φ)) := fun φ hφ => by
    obtain ⟨-, -, -, -, hI', -, -, -⟩ := hyp φ (hIlc φ hφ).1 (hIlc φ hφ).2
    exact ⟨hI'.1, hI'.2.1⟩
  have hWc : ∀ l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)), (∀ q ∈ l, q.1 ∉ Sg) →
      Z.WhittakerCoefficientAt (l.foldr (fun q f => RamanujanSelberg.hecke q.1 q.2 f) (Z.P fun g => h₀ g *
        (fun y : GT T r => ∫ p, (ψ0 p)⁻¹ * h (Function.update y w (y w * p)) ∂μ0) (prT T g))) 1 =
      Z.WhittakerCoefficientAt (l.foldr (fun q f => RamanujanSelberg.hecke q.1 q.2 f) (Z.P fun g => h₀ g * h (prT T g))) 1 := by
    intro l hl
    rw [hw', ArtinGaloisProofs.SpectralMeasureMeasurability.word_lin,
      ArtinGaloisProofs.SpectralMeasureMeasurability.whittakerCoefficient_one_sum_mul Z I c _ fun φ hφ => ArtinGaloisProofs.SpectralMeasureMeasurability.word_good l (hgood φ hφ)]
    set E := Z.WhittakerCoefficientAt (l.foldr (fun q f => RamanujanSelberg.hecke q.1 q.2 f) (Z.P fun g => h₀ g * h (prT T g))) 1
    have hE : E = ∫ p, E ∂μ0 := by simp
    rw [hE, ArtinGaloisProofs.RightAveraging.int_split μ0 Φ I hm hcov _ (integrable_const E)]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    show (∫ p in Φ ⁻¹' {φ}, (ψ0 p)⁻¹ ∂μ0) * _ = _
    rw [← integral_mul_const]
    refine setIntegral_congr_ae (hm φ hφ) ?_
    filter_upwards [haeMemParabolic, hpsi] with p hp0 hpn hpA
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hpA
    have hne : ψ0 p ≠ 0 := fun h0 => by
      rw [h0, inv_zero, norm_zero] at hpn; exact zero_ne_one hpn
    have k1 := ArtinGaloisProofs.RightAveraging.k1 Z Sg T hT h₀ hh₀ w V₀ P0 ψ0 h hPc hκ hInH.2.1 l hl p hp0
    have e2 : Z.P (fφ φ) = Z.P fun g => h₀ g * h (prT T g * Pi.mulSingle w p) := by rw [← hpA]
    rw [e2, k1, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have key : Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν' d' := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hSM'
    exact ⟨h1, h2, h3, h4, fun l hl => ⟨(h5 l hl).1, by rw [(h5 l hl).2, hWc l hl]⟩⟩
  exact ((hS Sg _ L B hUnr hInH hL hLev hB hSob).2 ν d ν' d' hSM key F hF.1 hF.2).symm
