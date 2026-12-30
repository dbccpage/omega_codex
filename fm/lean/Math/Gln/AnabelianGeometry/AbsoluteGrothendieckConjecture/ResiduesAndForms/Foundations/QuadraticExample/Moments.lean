import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.QuadraticExample.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Main

namespace AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample

open MvPolynomial

noncomputable section

theorem moment_hypotheses_two_visible_points (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] (hK : isDiscretelyValuedNorm K) :
    ∃ (HH : Type) (_ : Field HH) (_ : Algebra (GaussCompletion K 2) HH)
      (_ : FiniteDimensional (GaussCompletion K 2) HH) (_ : IsGalois (GaussCompletion K 2) HH)
      (D' : Fin (2 + 1) → Derivation ℤ HH HH) (u : Fin 2 → Fin (2 + 1) → HH) (M : Fin 2 → HH)
      (x : Fin 4 → Fin (2 + 1) → K),
      (∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K 2 j f)) ∧
      Function.Injective u ∧ (∀ y, u y 0 = 1) ∧ (∀ y j, u y j ≠ 0) ∧ (∀ y, M y ≠ 0) ∧
      (∀ σ : HH ≃ₐ[GaussCompletion K 2] HH, ∃ π : Equiv.Perm (Fin 2),
        ∀ y, (∀ j, σ (u y j) = u (π y) j) ∧ σ (M y) = M (π y)) ∧
      (∀ y i k, D' i (M y * u y k) = D' k (M y * u y i)) ∧
      (∀ y i j k, D' i (u y j) * u y k = D' k (u y j) * u y i) ∧
      (∀ c j, x c j ≠ 0) ∧
      (∀ j k, ∑ y, M y * u y j * u y k = algebraMap _ HH
        (∑ c, gaussCompletionConst K 2 (x c j * x c k) / ∑ l, gaussCompletionConst K 2 (x c l) * gaussCompletionVar K 2 l)) ∧
      ∀ y, u y 1 ∉ Set.range fun f : MvRationalFunctionField K 2 => algebraMap (GaussCompletion K 2) HH (toGaussCompletion K 2 f) := by
  obtain ⟨HH, i1, i2, i3, i4, D', u, M, x, h, hnr⟩ := irrationalVisiblePointsWitness_thm K hK
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  have _ := momentsRationality_thm K hK 2 HH D' h1 (Fin 2) u M h2 h3 h4 h5 h6 h7 h8 (Fin 4) x h9 h10
  exact ⟨HH, i1, i2, i3, i4, D', u, M, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hnr⟩

end

end AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample
