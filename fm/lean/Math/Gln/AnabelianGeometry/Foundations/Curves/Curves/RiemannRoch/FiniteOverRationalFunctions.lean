import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace K

open B Polynomial

variable (k F : Type) [Field k] [Field F] [Algebra k F]

noncomputable def FunFieldTranscendental (h : IsFunField k F) : F := Classical.choose h.2.1

theorem funFieldTranscendental_spec (h : IsFunField k F) : Transcendental k (FunFieldTranscendental k F h) ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin k {FunFieldTranscendental k F h}) F :=
  Classical.choose_spec h.2.1

noncomputable def RatFuncEmbeddingOfFunField (h : IsFunField k F) : RatFunc k →ₐ[k] F :=
  RatFunc.liftAlgHom (Polynomial.aeval (FunFieldTranscendental k F h)) (by
    intro p hp
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    have := (funFieldTranscendental_spec k F h).1
    exact fun h0 => hp (by
      by_contra hne
      exact this ⟨p, hne, h0⟩))

end K
end PadicSections

namespace PadicSections
namespace K
open B Polynomial
variable (k F : Type) [Field k] [Field F] [Algebra k F]

theorem ratFuncEmbeddingOfFunField_X (h : IsFunField k F) : RatFuncEmbeddingOfFunField k F h RatFunc.X = FunFieldTranscendental k F h := by
  unfold RatFuncEmbeddingOfFunField
  rw [← RatFunc.algebraMap_X, ← div_one (algebraMap _ (RatFunc k) Polynomial.X),
    ← map_one (algebraMap k[X] (RatFunc k)), RatFunc.liftAlgHom_apply_div]
  simp

theorem fieldRange_ratFuncEmbedding (h : IsFunField k F) :
    (RatFuncEmbeddingOfFunField k F h).fieldRange = IntermediateField.adjoin k {FunFieldTranscendental k F h} := by
  rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
    Set.image_singleton, ratFuncEmbeddingOfFunField_X]

@[instance_reducible] noncomputable def RatFuncAlgebra (h : IsFunField k F) : Algebra (RatFunc k) F :=
  (RatFuncEmbeddingOfFunField k F h).toRingHom.toAlgebra

theorem ratFuncAlgebra_isScalarTower₂ (h : IsFunField k F) :
    @IsScalarTower k (RatFunc k) F _ (RatFuncAlgebra k F h).toSMul _ := by
  let _ := RatFuncAlgebra k F h
  exact IsScalarTower.of_algebraMap_eq fun c => ((RatFuncEmbeddingOfFunField k F h).commutes c).symm

end K
end PadicSections

namespace PadicSections
namespace K
open B Polynomial
variable (k F : Type) [Field k] [Field F] [Algebra k F]

theorem ratFuncAlgebra_isAlgebraic₂ (h : IsFunField k F) :
    @Algebra.IsAlgebraic (RatFunc k) F _ _ (RatFuncAlgebra k F h) := by
  let _ := RatFuncAlgebra k F h
  set E := IntermediateField.adjoin k {FunFieldTranscendental k F h} with hEdef
  have hR : E = (RatFuncEmbeddingOfFunField k F h).fieldRange := (fieldRange_ratFuncEmbedding k F h).symm
  have hmem : ∀ r : RatFunc k, RatFuncEmbeddingOfFunField k F h r ∈ E := fun r => by
    rw [hR]; exact ⟨r, rfl⟩
  let f : RatFunc k →+* E := (RatFuncEmbeddingOfFunField k F h).toRingHom.codRestrict E.toSubfield hmem
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [hR] at hy
    obtain ⟨r, rfl⟩ := hy
    exact ⟨r, rfl⟩
  have hE := (funFieldTranscendental_spec k F h).2
  refine ⟨fun a => ?_⟩
  exact IsAlgebraic.of_ringHom_of_comp_eq (f := f) (g := RingHom.id F)
    (hE.isAlgebraic a) hf Function.injective_id (by ext r; rfl)

end K
end PadicSections

namespace PadicSections
namespace K
open B Polynomial
variable (k F : Type) [Field k] [Field F] [Algebra k F]

theorem ratFuncAlgebra_finiteDimensional₂ (h : IsFunField k F) :
    @FiniteDimensional (RatFunc k) F _ _ (RatFuncAlgebra k F h).toModule := by
  let _ := RatFuncAlgebra k F h
  have _ := ratFuncAlgebra_isScalarTower₂ k F h
  have _ := ratFuncAlgebra_isAlgebraic₂ k F h
  obtain ⟨S, hS⟩ := h.1
  have hint : ∀ x ∈ (S : Set F), IsIntegral (RatFunc k) x := fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hfin := IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin (RatFunc k) (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    have h1 : (⊤ : IntermediateField k F) ≤
        (IntermediateField.adjoin (RatFunc k) (S : Set F)).restrictScalars k := by
      rw [← hS, IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin _ _
    intro y _
    exact h1 (IntermediateField.mem_top (x := y))
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := RatFunc k) (E := F)).toLinearEquiv.finiteDimensional

end K
end PadicSections
