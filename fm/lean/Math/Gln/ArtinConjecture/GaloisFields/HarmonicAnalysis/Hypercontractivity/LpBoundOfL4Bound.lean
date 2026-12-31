import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.CoefficientLength
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.NormReduction
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies

variable {B : Base} (W : TowerWithFamilies B)

lemma pow_mem_boundedLength (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) {l : ℝ} {f : W.K → ℂ} (hf : f ∈ W.LenK i l) (m : ℕ) (hm : 1 ≤ m) :
    f ^ m ∈ W.LenK i (l ^ m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simpa using hf
    · rw [pow_succ, pow_succ]
      exact ArtinGaloisProofs.A6Poly.mul_mem_compactLengthSpace W ArtinGalois.MeanValueTheory.mono_holds hB i (ih hpos) hf

theorem lp_bound_of_l2_l4_bound (hB : B.toPlaces.HasBoundedNormMultiplicity) (hP : IsProbabilityMeasure W.μK)
    (h4 : ∀ ε > (0 : ℝ), ∃ C, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, W.integralLpNorm 4 f ≤ C * l ^ ε * W.integralLpNorm 2 f) :
    ∀ p ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, W.integralLpNorm p f ≤ K * l ^ ε * W.integralLpNorm 1 f := by
  intro p hp ε hε
  let F : ℝ → Set (W.K → ℂ) := fun l => {f | ∃ i, f ∈ W.LenK i l}
  obtain ⟨K, hK⟩ := reduce W.μK F (fun l f ⟨i, hf⟩ => ArtinGaloisProofs.A6Poly.measurableBounded_of_mem_compactLengthSpace W i hf)
    (fun l _ f ⟨i, hf⟩ m hm => ⟨i, pow_mem_boundedLength W hB i hf m hm⟩)
    (fun ε hε => by
      obtain ⟨C, hC⟩ := h4 ε hε
      exact ⟨C, fun l hl f ⟨i, hf⟩ => hC i l hl f hf⟩) p hp ε hε
  exact ⟨K, fun i l hl f hf => hK l hl f ⟨i, hf⟩⟩
end ArtinGaloisProofs.FourthMomentBound
