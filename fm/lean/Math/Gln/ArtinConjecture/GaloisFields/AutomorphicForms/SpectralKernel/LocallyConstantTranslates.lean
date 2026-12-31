import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LeftEquivariance
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities
open LocalCorrespondence (lf)

theorem ae_zero_of {X : Type} [MeasurableSpace X] {ν : Measure X} {Q : X → ℂ} (hQ : Integrable Q ν)
    (h : ∀ F : X → ℂ, IsBoundedMeasurable₃ F → ∫ x, F x * Q x ∂ν = 0) : Q =ᵐ[ν] 0 := by
  refine hQ.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  have e := h (s.indicator 1) ⟨measurable_const.indicator hs, 1, fun x => by by_cases hx : x ∈ s <;> simp [hx]⟩
  rw [← e, ← integral_indicator hs]
  congr 1; funext x; by_cases hx : x ∈ s <;> simp [hx]

theorem int_bdd {X : Type} [MeasurableSpace X] {ν : Measure X} {F Q : X → ℂ} (hF : IsBoundedMeasurable₃ F) (hQ : Integrable Q ν) :
    Integrable (fun x => F x * Q x) ν := by
  obtain ⟨hm, M, hM⟩ := hF
  exact hQ.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall hM)

theorem boundedMeasurable_mul₂ {X : Type} [MeasurableSpace X] {F G : X → ℂ} (hF : IsBoundedMeasurable₃ F) (hG : IsBoundedMeasurable₃ G) : IsBoundedMeasurable₃ (fun x => F x * G x) := by
  obtain ⟨hm, M, hM⟩ := hF
  obtain ⟨hm', M', hM'⟩ := hG
  refine ⟨hm.mul hm', M * M', fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM x) (hM' x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem sobolev_of_order_le [IsTotallyComplex k] (Z : Fix k r) {j j' : ℕ} (hj : j' ≤ j) {B : ℝ} {w : RamanujanSelberg.G k r → ℂ}
    (hs : Z.Sob j B w) : Z.Sob j' B w := fun l hl =>
  let ⟨a, b, c⟩ := hs l (hl.trans hj)
  ⟨a, b, fun hl' => c (lt_of_lt_of_le hl' hj)⟩

theorem lc_right (T : Finset (RamanujanSelberg.Pl k)) (w : T) (y : GL (Fin r) (w.1.adicCompletion k)) {h : GT T r → ℂ}
    (h1 : IsLocallyConstant h) (h2 : HasCompactSupport h) :
    IsLocallyConstant (fun z : GT T r => h (z * Pi.mulSingle w y)) ∧ HasCompactSupport (fun z : GT T r => h (z * Pi.mulSingle w y)) :=
  ⟨h1.comp_continuous (continuous_mul_const _), h2.comp_homeomorph (Homeomorph.mulRight _)⟩

theorem lc_left (T : Finset (RamanujanSelberg.Pl k)) (w : T) (y : GL (Fin r) (w.1.adicCompletion k)) {h : GT T r → ℂ}
    (h1 : IsLocallyConstant h) (h2 : HasCompactSupport h) :
    IsLocallyConstant (fun z : GT T r => h (Pi.mulSingle w y * z)) ∧ HasCompactSupport (fun z : GT T r => h (Pi.mulSingle w y * z)) :=
  ⟨h1.comp_continuous (continuous_const_mul _), h2.comp_homeomorph (Homeomorph.mulLeft _)⟩

end ArtinGaloisProofs.SpectralMeasureRelations
