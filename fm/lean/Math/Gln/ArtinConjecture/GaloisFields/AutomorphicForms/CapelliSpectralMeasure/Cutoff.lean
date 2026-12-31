import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.SquareIntegrable
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements

def gA {k : Type} [Field k] [NumberField k] (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (e : Dat k → ℂ) (A : ℝ) : Dat k → ℂ :=
  Set.indicator ({x | ∃ S, IsDatumOfIsobaricSum Sg r S x} ∩ {x | ‖e x‖ ≤ A}) (fun _ => (1 : ℂ))

lemma norm_gA_le_one {k : Type} [Field k] [NumberField k] (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (e : Dat k → ℂ) (A : ℝ) (x : Dat k) :
    ‖gA Sg r e A x‖ ≤ 1 := by
  unfold gA
  by_cases h : x ∈ {x | ∃ S, IsDatumOfIsobaricSum Sg r S x} ∩ {x | ‖e x‖ ≤ A}
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

lemma isX_and_eq_one_of_gA_ne_zero {k : Type} [Field k] [NumberField k] (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (e : Dat k → ℂ) (A : ℝ) (x : Dat k)
    (h : gA Sg r e A x ≠ 0) : ((∃ S, IsDatumOfIsobaricSum Sg r S x) ∧ ‖e x‖ ≤ A) ∧ gA Sg r e A x = 1 := by
  unfold gA at h ⊢
  by_cases hx : x ∈ {x | ∃ S, IsDatumOfIsobaricSum Sg r S x} ∩ {x | ‖e x‖ ≤ A}
  · exact ⟨hx, by simp [Set.indicator_of_mem hx]⟩
  · simp [Set.indicator_of_notMem hx] at h

lemma measurable_gA {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ} (hXM : IsobaricDataBorel) (Sg : Finset (RamanujanSelberg.Pl k))
    {e : Dat k → ℂ} (he : Measurable e) (A : ℝ) : Measurable (gA Sg r e A) :=
  measurable_const.indicator ((hXM k r Sg).1.inter (measurableSet_le he.norm measurable_const))

lemma bm0 {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ} (hXM : IsobaricDataBorel) (Sg : Finset (RamanujanSelberg.Pl k))
    {e : Dat k → ℂ} (he : Measurable e) {F : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) (A : ℝ) : IsBoundedMeasurable₃ (fun x => F x * gA Sg r e A x) := by
  obtain ⟨MF, hMF⟩ := hF.2
  refine ⟨hF.1.mul (measurable_gA hXM Sg he A), MF, fun x => ?_⟩
  rw [norm_mul]
  calc ‖F x‖ * ‖gA Sg r e A x‖ ≤ MF * 1 :=
        mul_le_mul (hMF x) (norm_gA_le_one Sg r e A x) (norm_nonneg _) ((norm_nonneg _).trans (hMF x))
    _ = MF := mul_one _

lemma bm1 {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ} (hXM : IsobaricDataBorel) (Sg : Finset (RamanujanSelberg.Pl k))
    {e : Dat k → ℂ} (he : Measurable e) {F : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) (A : ℝ) :
    IsBoundedMeasurable₃ (fun x => F x * gA Sg r e A x * e x) := by
  obtain ⟨MF, hMF⟩ := hF.2
  have hM0 : 0 ≤ MF := (norm_nonneg _).trans (hMF 0)
  refine ⟨(hF.1.mul (measurable_gA hXM Sg he A)).mul he, MF * max A 0, fun x => ?_⟩
  by_cases h : gA Sg r e A x = 0
  · simp [h]; positivity
  · obtain ⟨⟨-, hA⟩, h1⟩ := isX_and_eq_one_of_gA_ne_zero Sg r e A x h
    show ‖F x * gA Sg r e A x * e x‖ ≤ MF * max A 0
    rw [h1, mul_one, norm_mul]
    exact mul_le_mul (hMF x) (hA.trans (le_max_left _ _)) (norm_nonneg _) hM0

end ArtinGaloisProofs.CapelliSmoothing
