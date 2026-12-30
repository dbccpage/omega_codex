import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.MultinomialFormula
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

theorem meanK_zero_left (a : B.P → ℂ) : W.placewiseMean i 0 a = 0 := by
  unfold TowerWithFamilies.placewiseMean TowerWithFamilies.meanTr
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  exact tendsto_const_nhds.limUnder_eq

theorem meanK_sum_smul₂ (hMeanStatement : ArtinGalois.MeanValueSeriesProperties.Mean) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hA3 : W.A3 c) (l : ℝ) (hl : 1 ≤ l) {ι : Type}
    (s : Finset ι) (F : ι → W.K → ℂ) (a : ι → ℂ) (hF : ∀ k ∈ s, F k ∈ W.LenK i l) (x : B.P → ℂ) (M : ℝ)
    (hx : ∀ p, ‖x p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) :
    W.placewiseMean i (∑ k ∈ s, a k • F k) x = ∑ k ∈ s, a k * W.placewiseMean i (F k) x := by
  induction s using Finset.induction_on with
  | empty => simp [meanK_zero_left]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have hF' : ∀ k' ∈ s, F k' ∈ W.LenK i l := fun k' h' => hF k' (Finset.mem_insert_of_mem h')
    have hmem : ∑ k' ∈ s, a k' • F k' ∈ W.LenK i l := Submodule.sum_mem _ fun k' h' => Submodule.smul_mem _ _ (hF' k' h')
    rw [((hMeanStatement B c W hPax hA3).2 i l hl (F k) (hF k (Finset.mem_insert_self k s))).2.2.1 _ hmem (a k) M x hx, ih hF']

end world
end ArtinGaloisProofs.A6Flat
