import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.FullStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.FormsToCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Curve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.FormPullbackInjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.CurveUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.ResidueFormula

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂


theorem sum_mul_gaussCompletionVar_ne_zero (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (x : Fin (d + 1) → K) (hx : x ≠ 0) : ∑ l, gaussCompletionConst K d (x l) * gaussCompletionVar K d l ≠ 0 := by
  have e : ∑ l, gaussCompletionConst K d (x l) * gaussCompletionVar K d l =
      toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) (∑ l, C (x l) * X l)) := by
    simp only [map_sum, map_mul, gaussCompletionConst, gaussCompletionVar, RingHom.comp_apply]
    rfl
  rw [e]
  intro h0
  have h1 : algebraMap _ (MvRationalFunctionField K d) (∑ l, C (x l) * X l : MvPolynomial (Fin (d + 1)) K) =
      algebraMap _ (MvRationalFunctionField K d) 0 := by
    rw [map_zero]; exact (toGaussCompletion K d).injective (h0.trans (map_zero _).symm)
  have h2 := IsFractionRing.injective (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) h1
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hx
  apply hl
  have h3 := congrArg (coeff (Finsupp.single l 1)) h2
  simpa [coeff_sum, coeff_C_mul, coeff_X', Finsupp.single_left_inj one_ne_zero] using h3

theorem sum_points_eq_zero_of_contraction (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (hx : ∀ c, x c ≠ 0) (S : Fin (d + 1) → Fin (d + 1) → HH)
    (hS : ∀ k, ∑ j, extensionVar K d HH j * S j k = 0)
    (hSx : ∀ j k, S j k = algebraMap _ HH
      (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l)) :
    ∀ k, ∑ c, x c k = 0 := by
  intro k
  have key : ∀ c, ∑ j, gaussCompletionVar K d j * (gaussCompletionConst K d (x c j * x c k) /
      ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l) = gaussCompletionConst K d (x c k) := by
    intro c
    have hP := sum_mul_gaussCompletionVar_ne_zero K d (x c) (hx c)
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, div_eq_iff hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  have h2 : ∑ j, extensionVar K d HH j * S j k = algebraMap _ HH (gaussCompletionConst K d (∑ c, x c k)) := by
    simp_rw [hSx _ k]
    simp only [extensionVar, ← map_mul, ← map_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, map_sum]
    exact Finset.sum_congr rfl fun c _ => key c
  rw [hS k] at h2
  have h3 : gaussCompletionConst K d (∑ c, x c k) = 0 :=
    (algebraMap (GaussCompletion K d) HH).injective (h2.symm.trans (map_zero _).symm)
  exact (gaussCompletionConst K d).injective (h3.trans (map_zero _).symm)

theorem sum_points_eq_zero_of_rawFormCoeffData (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {I : Type} [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) (ρ : I → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (hdat : rawFormCoeffData K d HH D' m E yv ρ x) :
    ∀ k, ∑ c, x c k = 0 := by
  obtain ⟨_, hE, _, hx, hAb⟩ := hdat
  refine sum_points_eq_zero_of_contraction K d HH x hx (fun j k => ∑ i, extensionConstHom K d HH (m i) * E i j k) ?_ hAb
  intro k
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hE i with h0 | ⟨_, hρ, _, hθ, _, _⟩
  · simp [h0]
  · calc ∑ j, extensionVar K d HH j * (extensionConstHom K d HH (m i) * E i j k)
        = extensionConstHom K d HH (m i) * ρ i * yv i k * ∑ j, extensionVar K d HH j * yv i j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [hρ]; ring
      _ = 0 := by rw [hθ, mul_zero]

def abAB_three_all : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K),
    isHyperplaneMomentData K d HH D' u M x → abAB_three K d HH D' u M x

theorem abAB_three_all_thm : abAB_three_all := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x hyp _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk N yr hyr b i hi G
    _ _ _ _ _ ι hι w q a hqa n A B hA hB hBq φ hφ
  exact localResidueSumFormula_thm K hK d HH D' Y u M Γ x hyp hKH Ω hKΩ k hk N yr hyr b i hi G ι hι w q a hqa n A B
    hA hB hBq φ hφ

theorem abAB_whole_thm : abAB_whole := by
  have hres3 := abAB_three_all_thm
  intro K _ _ _ _ hK d HH _ _ _ _ D' I _ m E yv ρ Γ _ x hdat
  refine ⟨sum_points_eq_zero_of_rawFormCoeffData K d HH D' m E yv ρ x hdat, ?_⟩
  obtain ⟨h, hh, φ, hφc, hφκ, hφθ, hφD, HH', iF, iA, iFD, iG, ψ, hψ, D'', hD'', Y, iY, u, M,
    hyp, hvis, hinv⟩ := coordinateDataOfRawForms_thm K hK d HH D' I m E yv ρ Γ x hdat
  refine ⟨h, hh, φ, hφc, hφκ, hφθ, hφD, HH', iF, iA, iFD, iG, ψ, hψ, D'', hD'', Y, iY, u, M,
    hyp, hvis, hinv, ?_, ?_, ?_, hres3 K hK d HH' D'' Y u M Γ _ hyp, ?_⟩
  · intro Ω _ _ Q hQ hθ y hP
    exact hyperplaneSectionPoints_holds K hK d HH' D'' Y u M Γ _ hyp Ω Q hQ hθ y hP
  · intro y
    exact visiblePointClosureIsCurve_thm K hK d HH' D'' Y u M Γ _ hyp y
  · intro _ hKH
    obtain ⟨ω, h1, h2, h3, h4⟩ := componentFormsPullback_thm K hK d HH' D'' Y u M Γ _ hyp hKH
    refine ⟨ω, h1, h2, h3, h4, ?_⟩
    intro y w ν hν
    have h0 := formPullbackInjective_thm K hK d HH' D'' Y u M Γ _ hyp hKH y (ν - ω y w)
      (fun i ℓ hℓ => by rw [map_sub, hν i ℓ hℓ, h3 y w i ℓ hℓ, sub_self])
    exact sub_eq_zero.mp h0
  · intro Z hZ hpts n P hP
    exact visiblePointCurveUniqueness_thm K hK d HH' D'' Y u M Γ _ hyp Z hZ hpts n P hP

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
