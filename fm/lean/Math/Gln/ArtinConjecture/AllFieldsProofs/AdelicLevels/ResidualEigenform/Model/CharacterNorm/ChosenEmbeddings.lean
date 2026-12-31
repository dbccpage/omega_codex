import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterNorm.Embeddings
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HighestWeightCharacter.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

theorem complexConj_complexConj_apply (x : k) : cj k (cj k x) = x := IsCMField.complexConj_apply_apply k x

theorem placeOfEmbedding_comp_complexConj (τ : k →+* AutomorphyLiftingStatement.Ql p) : DefiniteUnitaryGroup.placeOfEmbedding₄ (τ.comp (cj k)) = cP (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) := ArtinGaloisProofs.CoefficientPlaceEmbedding.placeOf_comp_complexConj τ

theorem comp_complexConj_comp_complexConj (τ : k →+* AutomorphyLiftingStatement.Ql p) : (τ.comp (cj k)).comp (cj k) = τ :=
  RingHom.ext fun x => by simp only [RingHom.comp_apply, complexConj_complexConj_apply]

theorem comp_modelPadicEmbeddingOfComplex (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (φ : k →+* ℂ) : ι.toRingHom.comp (ModelCoefficientSystem.modelPadicEmbeddingOfComplex ι φ) = φ :=
  RingHom.ext fun x => by simp [ModelCoefficientSystem.modelPadicEmbeddingOfComplex]

theorem comp_complexConj_eq_conjugate (φ : k →+* ℂ) : φ.comp (cj k) = ComplexEmbedding.conjugate φ :=
  RingHom.ext fun x => by
    rw [ComplexEmbedding.conjugate_coe_eq]; exact IsCMField.complexEmbedding_complexConj k φ x

theorem mk_chosenEmbedding (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (P : Finset (Pl k)) (j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) :
    (InfinitePlace.mk (ι.toRingHom.comp (sg n ι P j)) : InfinitePlace k) = j := by
  unfold sg
  split
  · rw [comp_modelPadicEmbeddingOfComplex]; exact InfinitePlace.mk_embedding (j : InfinitePlace k)
  · rw [← RingHom.comp_assoc, comp_modelPadicEmbeddingOfComplex, comp_complexConj_eq_conjugate, InfinitePlace.mk_conjugate_eq]
    exact InfinitePlace.mk_embedding (j : InfinitePlace k)

theorem plOf_sg_mem {W₀ P : Finset (Pl k)} (hH : ArtinAllFieldsProofs.ResidualEigenfunction.IsHalf p W₀ P) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ)
    (j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) : DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) ∈ P := by
  unfold sg
  split
  · assumption
  · rename_i h
    rw [placeOfEmbedding_comp_complexConj]
    exact (hH.tot _ (p_mem _)).resolve_left h

theorem chosenEmbedding_mk {W₀ P : Finset (Pl k)} (hH : ArtinAllFieldsProofs.ResidualEigenfunction.IsHalf p W₀ P) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ)
    (τ : k →+* AutomorphyLiftingStatement.Ql p) (hτ : DefiniteUnitaryGroup.placeOfEmbedding₄ τ ∈ P) :
    sg n ι P (InfinitePlace.mk (ι.toRingHom.comp τ) : InfinitePlace k) = τ := by
  have hcj : ∀ x, ι.symm (ComplexEmbedding.conjugate (ι.toRingHom.comp τ) x) = τ (cj k x) := by
    intro x
    rw [← comp_complexConj_eq_conjugate, RingHom.comp_apply, RingHom.comp_apply]
    simp
  unfold sg
  rcases InfinitePlace.embedding_mk_eq (ι.toRingHom.comp τ) with h | h
  · have e : ModelCoefficientSystem.modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ (InfinitePlace.mk (ι.toRingHom.comp τ) : InfinitePlace k)) = τ := by
      show ModelCoefficientSystem.modelPadicEmbeddingOfComplex ι (InfinitePlace.mk (ι.toRingHom.comp τ)).embedding = τ
      rw [h]; exact RingHom.ext fun x => by simp [ModelCoefficientSystem.modelPadicEmbeddingOfComplex]
    rw [e, if_pos hτ]
  · have e : ModelCoefficientSystem.modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ (InfinitePlace.mk (ι.toRingHom.comp τ) : InfinitePlace k)) =
        τ.comp (cj k) := by
      show ModelCoefficientSystem.modelPadicEmbeddingOfComplex ι (InfinitePlace.mk (ι.toRingHom.comp τ)).embedding = _
      rw [h]; exact RingHom.ext fun x => by simp only [ModelCoefficientSystem.modelPadicEmbeddingOfComplex, RingHom.comp_apply]; exact hcj x
    rw [e, placeOfEmbedding_comp_complexConj, if_neg (hH.mem _ hτ).2, comp_complexConj_comp_complexConj]

theorem prod_chosenEmbedding_over_place {W₀ P : Finset (Pl k)} (hH : ArtinAllFieldsProofs.ResidualEigenfunction.IsHalf p W₀ P) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {w : Pl k}
    (hw : w ∈ P) (f : (k →+* AutomorphyLiftingStatement.Ql p) → ℝ) :
    ∏ j ∈ Finset.univ.filter (fun j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I => DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) = w), f (sg n ι P j) =
      ∏ τ ∈ Finset.univ.filter (fun τ : k →+* AutomorphyLiftingStatement.Ql p => DefiniteUnitaryGroup.placeOfEmbedding₄ τ = w), f τ := by
  refine Finset.prod_nbij' (fun j => sg n ι P j) (fun τ => (InfinitePlace.mk (ι.toRingHom.comp τ) : InfinitePlace k))
    (fun j hj => by simpa using hj) (fun τ hτ => ?_) (fun j _ => mk_chosenEmbedding ι P j) (fun τ hτ => ?_) (fun j _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    show DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P (InfinitePlace.mk (ι.toRingHom.comp τ) : InfinitePlace k)) = w
    rw [chosenEmbedding_mk hH ι τ (hτ ▸ hw), hτ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    exact chosenEmbedding_mk hH ι τ (hτ ▸ hw)

end ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
