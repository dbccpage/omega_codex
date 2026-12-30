import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.UnitaryWeightModel
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.TotallyComplexHighestWeight
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.RationalRepDecomposition₂ AutomorphicCohomology.TensorUniformDenominator ArtinGalois.RCt
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}
theorem mk_co (i : AutomorphicRepresentationsGL.CP E) : InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := InfinitePlace.mk_embedding _
theorem emb_bij : Function.Bijective (Sum.elim AutomorphicRepresentationsGL.coE fun i => ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → (E →+* ℂ)) := by
  constructor
  · have ne : ∀ i j : AutomorphicRepresentationsGL.CP E, AutomorphicRepresentationsGL.coE i ≠ ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE j) := fun i j e => by
      have : i = j := Subtype.ext (by rw [← mk_co i, e, InfinitePlace.mk_conjugate_eq, mk_co])
      subst this
      exact IsTotallyComplex.complexEmbedding_not_isReal (AutomorphicRepresentationsGL.coE i) e.symm
    rintro (i | i) (j | j) e
    · exact congrArg _ (Subtype.ext (by rw [← mk_co i, show AutomorphicRepresentationsGL.coE i = AutomorphicRepresentationsGL.coE j from e, mk_co]))
    · exact absurd e (ne i j)
    · exact absurd e.symm (ne j i)
    · have : AutomorphicRepresentationsGL.coE i = AutomorphicRepresentationsGL.coE j := by
        have e' : ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE j) := e
        simpa using congrArg ComplexEmbedding.conjugate e'
      exact congrArg _ (Subtype.ext (by rw [← mk_co i, this, mk_co]))
  · intro τ
    let i : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
    have hc : AutomorphicRepresentationsGL.coE i = (InfinitePlace.mk τ).embedding := rfl
    rcases InfinitePlace.embedding_mk_eq τ with e | e
    · exact ⟨.inl i, by simp [hc, e]⟩
    · exact ⟨.inr i, by simp [hc, e]⟩
variable (E) in
def eT : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E ≃ (E →+* ℂ) := Equiv.ofBijective _ emb_bij
theorem eT_l (i : AutomorphicRepresentationsGL.CP E) : (eT E).symm (AutomorphicRepresentationsGL.coE i) = .inl i := (Equiv.symm_apply_eq _).2 rfl
theorem eT_r (i : AutomorphicRepresentationsGL.CP E) : (eT E).symm (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) = .inr i := (Equiv.symm_apply_eq _).2 rfl
def wOf (X : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel N) : WeightWithModels E N where
  a τ := (X ((eT E).symm τ)).a
  anti τ := (X _).anti
  d i := (X (.inl i)).e
  d' i := (X (.inr i)).e
  ξ i := (X (.inl i)).ξ
  ξ' i := (X (.inr i)).ξ
  hw i := by
    show DefiniteUnitaryGroup.IsHighestWeightRep (X ((eT E).symm (AutomorphicRepresentationsGL.coE i))).a _
    rw [eT_l]; exact (X _).hw
  hw' i := by
    show DefiniteUnitaryGroup.IsHighestWeightRep (X ((eT E).symm (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)))).a _
    rw [eT_r]; exact (X _).hw
def eta (X : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel N) : (∀ t, Fin (X t).e) ≃ (wOf X).δ where
  toFun f i := (f (.inl i), f (.inr i))
  invFun g t := match t with
    | .inl i => (g i).1
    | .inr i => (g i).2
  left_inv f := by
    funext t
    cases t <;> rfl
  right_inv g := rfl
theorem tt_ent (X : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel N) {ι : Type} (ε : ι ≃ ∀ t, Fin (X t).e) (x : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ)
    (hx : ∀ i, x (.inr i) = Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (x (.inl i))) (a b : ι) :
    tt X ε x a b = (wOf X).ent (fun i => x (.inl i)) (eta X (ε a)) (eta X (ε b)) := by
  simp only [tt, of_apply, Fintype.prod_sum_type, WeightWithModels.ent, ← Finset.prod_mul_distrib, ← hx]
  rfl
end ArtinGaloisProofs.TotallyComplexHighestWeight
