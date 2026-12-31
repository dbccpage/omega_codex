import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Const

noncomputable section

namespace PadicSections
namespace G

open TensorProduct Polynomial

section
variable {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L] [Algebra k L] [Field F]
  [Algebra Om F] [Algebra L F] [Algebra k F] [IsScalarTower k Om F] [IsScalarTower k L F]

def TensorInclusion {R R' : Subalgebra k Om} (h : R ≤ R') :
    R ⊗[k] L →ₐ[k] R' ⊗[k] L :=
  Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id k L)

theorem mu_incl {R R' : Subalgebra k Om} (h : R ≤ R') (t : R ⊗[k] L) :
    TensorMulMap (F := F) R' (TensorInclusion h t) =
      TensorMulMap (F := F) R t := by
  have : (TensorMulMap (F := F) R').comp (TensorInclusion (L := L) h) =
      TensorMulMap (F := F) R := by
    apply Algebra.TensorProduct.ext'
    intro r a
    simp [TensorInclusion, tensorMulMap_tmul]
  exact congrArg (fun f : R ⊗[k] L →ₐ[k] F => f t) this

theorem tensorSpecialisation_tensorInclusion {R R' : Subalgebra k Om} (h : R ≤ R') (φ : R' →ₐ[k] k)
    (t : R ⊗[k] L) :
    TensorSpecialisation φ (TensorInclusion h t) =
      TensorSpecialisation (φ.comp (Subalgebra.inclusion h)) t := by
  have : (TensorSpecialisation φ).comp (TensorInclusion (L := L) h) =
      TensorSpecialisation (φ.comp (Subalgebra.inclusion h)) := by
    apply Algebra.TensorProduct.ext'
    intro r a
    simp [TensorInclusion, tensorSpecialisation_tmul]
  exact congrArg (fun f : R ⊗[k] L →ₐ[k] L => f t) this

theorem tensorMulMap_range_mono {R R' : Subalgebra k Om} (h : R ≤ R') {e : F}
    (he : e ∈ (TensorMulMap (L := L) (F := F) R).range) :
    e ∈ (TensorMulMap (L := L) (F := F) R').range := by
  obtain ⟨t, rfl⟩ := he
  exact ⟨TensorInclusion h t, mu_incl h t⟩

theorem exists_finset_mem_range_tensorMulMap {e : F}
    (he : e ∈ Algebra.adjoin Om (Set.range (algebraMap L F))) :
    ∃ A : Finset Om, e ∈ (TensorMulMap (L := L) (F := F)
      (Algebra.adjoin k (A : Set Om))).range := by
  classical
  induction he using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨∅, 1 ⊗ₜ a, by simp [tensorMulMap_tmul]⟩
  | algebraMap r =>
    refine ⟨{r}, ⟨r, Algebra.subset_adjoin (by simp)⟩ ⊗ₜ 1, ?_⟩
    simp [tensorMulMap_tmul]
  | add x y _ _ hx hy =>
    obtain ⟨A, hA⟩ := hx
    obtain ⟨B, hB⟩ := hy
    refine ⟨A ∪ B, ?_⟩
    have h1 : Algebra.adjoin k (A : Set Om) ≤ Algebra.adjoin k ((A ∪ B : Finset Om) : Set Om) :=
      Algebra.adjoin_mono (by simp)
    have h2 : Algebra.adjoin k (B : Set Om) ≤ Algebra.adjoin k ((A ∪ B : Finset Om) : Set Om) :=
      Algebra.adjoin_mono (by simp)
    exact Subalgebra.add_mem _ (tensorMulMap_range_mono h1 hA)
      (tensorMulMap_range_mono h2 hB)
  | mul x y _ _ hx hy =>
    obtain ⟨A, hA⟩ := hx
    obtain ⟨B, hB⟩ := hy
    refine ⟨A ∪ B, ?_⟩
    have h1 : Algebra.adjoin k (A : Set Om) ≤ Algebra.adjoin k ((A ∪ B : Finset Om) : Set Om) :=
      Algebra.adjoin_mono (by simp)
    have h2 : Algebra.adjoin k (B : Set Om) ≤ Algebra.adjoin k ((A ∪ B : Finset Om) : Set Om) :=
      Algebra.adjoin_mono (by simp)
    exact Subalgebra.mul_mem _ (tensorMulMap_range_mono h1 hA)
      (tensorMulMap_range_mono h2 hB)

end

end G
end PadicSections
