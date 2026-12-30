import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Reciprocity
import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.NormResidueDefs

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka O k : Type} [Field ka] [CommRing O] [IsLocalRing O] [Field k] [Algebra ka k] (j : ka →+* O)

def residueFieldAlgebraOfConstants : Algebra ka (IsLocalRing.ResidueField O) := ((IsLocalRing.residue O).comp j).toAlgebra

def residueEmbeddingComp (τ : @AlgHom ka (IsLocalRing.ResidueField O) k _ _ _ (residueFieldAlgebraOfConstants j) _) : O →+* k :=
  (τ : IsLocalRing.ResidueField O →+* k).comp (IsLocalRing.residue O)

theorem setOf_isLocalHom_eq_range_residueEmbeddingComp :
    {σ : O →+* k | IsLocalHom σ ∧ ∀ c, σ (j c) = algebraMap ka k c} = Set.range (residueEmbeddingComp j) := by
  letI := residueFieldAlgebraOfConstants j
  ext σ
  constructor
  · rintro ⟨hl, hc⟩
    refine ⟨{ IsLocalRing.ResidueField.lift σ with commutes' := fun c => ?_ }, ?_⟩
    · show IsLocalRing.ResidueField.lift σ (IsLocalRing.residue O (j c)) = _
      rw [IsLocalRing.ResidueField.lift_residue_apply, hc]
    · ext y
      simp [residueEmbeddingComp, IsLocalRing.ResidueField.lift_residue_apply]
  · rintro ⟨τ, rfl⟩
    refine ⟨?_, fun c => ?_⟩
    · unfold residueEmbeddingComp; infer_instance
    · show τ (IsLocalRing.residue O (j c)) = _
      exact τ.commutes c

theorem residueEmbeddingComp_injective : Function.Injective (residueEmbeddingComp (k := k) j) := by
  intro τ τ' h
  letI := residueFieldAlgebraOfConstants j
  ext y
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
  exact DFunLike.congr_fun h z

end

def constantsToPlaceRing {ka K : Type} [Field ka] [Field K] [Algebra ka K] (x : B.HPlace ka K) : ka →+* x.1 :=
  (algebraMap ka K).codRestrict x.1.toSubring fun c => x.2.1 c

theorem NG_eq_prod_embeddings {ka K k : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k]
    (T : UnitRootTestData ka K k) {R : Type} [CommRing R] [Algebra k R] (γ : Fin T.m → R) (x : B.HPlace ka K) :
    T.NormOnePlusAtPlace γ x = ∏ᶠ τ : @AlgHom ka (IsLocalRing.ResidueField x.1) k _ _ _ (residueFieldAlgebraOfConstants (constantsToPlaceRing x)) _,
      (1 + ∑ i, (τ (residueOrZero₂ x.1 (T.e i))) • γ i) := by
  unfold UnitRootTestData.NormOnePlusAtPlace
  show ∏ᶠ σ ∈ {σ : x.1 →+* k | IsLocalHom σ ∧ ∀ c, σ (constantsToPlaceRing x c) = algebraMap ka k c}, _ = _
  rw [setOf_isLocalHom_eq_range_residueEmbeddingComp, finprod_mem_range (residueEmbeddingComp_injective (constantsToPlaceRing x))]
  refine finprod_congr fun τ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold residueOrZero₂
  split_ifs with h
  · rfl
  · exact (map_zero τ).symm

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
