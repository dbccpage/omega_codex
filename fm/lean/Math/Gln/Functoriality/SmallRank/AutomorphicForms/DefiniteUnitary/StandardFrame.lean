import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace SplitPlaceFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
def complexPlaceOfEmbedding₂ (τ : E →+* ℂ) : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
theorem cpl_conjugate (τ : E →+* ℂ) : complexPlaceOfEmbedding₂ (ComplexEmbedding.conjugate τ) = complexPlaceOfEmbedding₂ τ :=
  Subtype.ext (InfinitePlace.mk_conjugate_eq τ)
theorem cpl_coE_eq_self (i : AutomorphicRepresentationsGL.CP E) : complexPlaceOfEmbedding₂ (AutomorphicRepresentationsGL.coE i) = i :=
  Subtype.ext (InfinitePlace.mk_embedding i.1)
theorem ne_conj (τ : E →+* ℂ) : ComplexEmbedding.conjugate τ ≠ τ := fun e => by
  have h : (InfinitePlace.mk τ).IsComplex := (complexPlaceOfEmbedding₂ τ).2
  rw [InfinitePlace.isComplex_mk_iff] at h
  exact h e
theorem embedding_complexPlace_eq_or_conjugate (τ : E →+* ℂ) : AutomorphicRepresentationsGL.coE (complexPlaceOfEmbedding₂ τ) = τ ∨ AutomorphicRepresentationsGL.coE (complexPlaceOfEmbedding₂ τ) = ComplexEmbedding.conjugate τ :=
  InfinitePlace.embedding_mk_eq τ
def ext (l : Wt E N) (τ : E →+* ℂ) (j : Fin N) : ℤ :=
  if AutomorphicRepresentationsGL.coE (complexPlaceOfEmbedding₂ τ) = τ then l (complexPlaceOfEmbedding₂ τ) j else -l (complexPlaceOfEmbedding₂ τ) j.rev
theorem extendWeight_placeEmbedding (l : Wt E N) (i : AutomorphicRepresentationsGL.CP E) : ext l (AutomorphicRepresentationsGL.coE i) = l i := by
  funext j
  simp only [ext, cpl_coE_eq_self, if_true]
theorem ext_anti (l : Wt E N) (hl : ∀ i, Antitone (l i)) (τ : E →+* ℂ) : Antitone (ext l τ) := fun a b hab => by
  simp only [ext]
  split_ifs
  · exact hl _ hab
  · exact neg_le_neg (hl _ (Fin.rev_le_rev.2 hab))
theorem extendWeight_conjugate (l : Wt E N) (τ : E →+* ℂ) (j : Fin N) :
    ext l (ComplexEmbedding.conjugate τ) j = -ext l τ j.rev := by
  simp only [ext, cpl_conjugate]
  rcases embedding_complexPlace_eq_or_conjugate τ with h | h
  · rw [if_neg (by rw [h]; exact (ne_conj τ).symm), if_pos h]
  · rw [if_pos h, if_neg (by rw [h]; exact ne_conj τ)]
    simp
theorem tensorMatrixEquiv_eq (t : FiniteAdelicAlgebra E (StandardMatrixAlgebra E N)) : TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t = MatrixLatticeDatum.BaseChangeMatrixAlgHom (AlgEquiv.refl) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => rw [MatrixAlgebraLatticeDatum.tensorMatrixEquiv_tmul₂, MatrixLatticeDatum.Ph_tmul_eq_smul_map]; rfl
end SplitPlaceFrame
open SplitPlaceFrame in
theorem fR0 : StandardFrameExistence := by
  refine ⟨fun E _ _ _ n => ⟨fun i => (congrArg InfinitePlace.embedding (InfinitePlace.mk_embedding i.1)).symm, ?_⟩, ?_⟩
  · refine ⟨⟨AlgEquiv.refl, 1, 1, e0 E (n + 1), fun _ => 1, by simp, fun b => ?_, by simp, fun x => ?_, MatrixAlgebraLatticeDatum.e0_star,
      fun i b => ?_, fun i => ?_⟩, rfl, rfl, rfl, rfl⟩
    · simp [Matrix.star_eq_conjTranspose]
    · simp [MatrixAlgebraLatticeDatum.e0_val, tensorMatrixEquiv_eq]
    · simp [A0]
    · rw [A0_S]
      simp [A0]
  · intro E _ _ _ 𝔅 _ _ _ _ _ N A hN l hl
    choose d ξ hw using fun i => DefiniteUnitaryGroup.tHW N (ext l (A.φ i)) (ext_anti l hl _)
    exact ⟨⟨ext l, ext_anti l hl, extendWeight_conjugate l, d, ξ, hw⟩, funext fun i => extendWeight_placeEmbedding l i⟩
end UnitaryTraceFormula
