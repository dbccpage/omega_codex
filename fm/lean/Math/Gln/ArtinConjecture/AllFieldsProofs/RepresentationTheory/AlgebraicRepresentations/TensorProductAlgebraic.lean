import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.RationalMatrixCoefficients
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix

theorem ArtinAllFieldsProofs.P3_11.tensorRepAlgebraic_holds : ArtinAllFieldsProofs.P3_11.TensorRepAlgebraic := by
  unfold ArtinAllFieldsProofs.P3_11.TensorRepAlgebraic
  intro E _ a b l₁ l₂
  refine ArtinAllFieldsLemmas.LeviRepPolynomial.isAlgebraicLeviRep_of_regular_entries _ fun p q => ?_
  exact ArtinAllFieldsLemmas.LeviRepPolynomial.IsRegularFunction.mul
    (ArtinAllFieldsLemmas.LeviRepPolynomial.IsRegularFunction.prod Finset.univ fun i _ => ArtinAllFieldsLemmas.LeviRepPolynomial.IsRegularFunction.mul
      (ArtinAllFieldsLemmas.LeviRepPolynomial.IsRegularFunction.fst _ _ (l₁.hw i) _ _ _) (ArtinAllFieldsLemmas.LeviRepPolynomial.IsRegularFunction.fst _ _ (l₁.hw' i) _ _ _))
    (ArtinAllFieldsLemmas.LeviRepPolynomial.IsRegularFunction.prod Finset.univ fun i _ => ArtinAllFieldsLemmas.LeviRepPolynomial.IsRegularFunction.mul
      (ArtinAllFieldsLemmas.LeviRepPolynomial.IsRegularFunction.snd _ _ (l₂.hw i) _ _ _) (ArtinAllFieldsLemmas.LeviRepPolynomial.IsRegularFunction.snd _ _ (l₂.hw' i) _ _ _))
