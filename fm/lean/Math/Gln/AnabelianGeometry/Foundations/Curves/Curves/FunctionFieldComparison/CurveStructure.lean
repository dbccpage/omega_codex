import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace K
namespace FunctionFieldComparison

open B Polynomial

variable (k F : Type) [Field k] [Field F] [Algebra k F]

noncomputable def ChosenTranscendental₂ (h : IsFunField k F) : F := Classical.choose h.2.1

theorem chosenTranscendental_spec (h : IsFunField k F) : Transcendental k (ChosenTranscendental₂ k F h) ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin k {ChosenTranscendental₂ k F h}) F :=
  Classical.choose_spec h.2.1

noncomputable def RatFuncEmbedding₃ (h : IsFunField k F) : RatFunc k →ₐ[k] F :=
  RatFunc.liftAlgHom (Polynomial.aeval (ChosenTranscendental₂ k F h)) (by
    intro p hp
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    have := (chosenTranscendental_spec k F h).1
    exact fun h0 => hp (by
      by_contra hne
      exact this ⟨p, hne, h0⟩))

end FunctionFieldComparison
end K
end PadicSections

namespace PadicSections
namespace K
namespace FunctionFieldComparison
open B Polynomial
variable (k F : Type) [Field k] [Field F] [Algebra k F]

theorem ratFuncEmbedding_X₂ (h : IsFunField k F) : RatFuncEmbedding₃ k F h RatFunc.X = ChosenTranscendental₂ k F h := by
  unfold RatFuncEmbedding₃
  rw [← RatFunc.algebraMap_X, ← div_one (algebraMap _ (RatFunc k) Polynomial.X),
    ← map_one (algebraMap k[X] (RatFunc k)), RatFunc.liftAlgHom_apply_div]
  simp

theorem ratFuncEmbedding_fieldRange (h : IsFunField k F) :
    (RatFuncEmbedding₃ k F h).fieldRange = IntermediateField.adjoin k {ChosenTranscendental₂ k F h} := by
  rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
    Set.image_singleton, ratFuncEmbedding_X₂]

@[instance_reducible] noncomputable def RatFuncAlgebra₃ (h : IsFunField k F) : Algebra (RatFunc k) F :=
  (RatFuncEmbedding₃ k F h).toRingHom.toAlgebra

theorem ratFuncAlgebra_isScalarTower (h : IsFunField k F) :
    @IsScalarTower k (RatFunc k) F _ (RatFuncAlgebra₃ k F h).toSMul _ := by
  let _ := RatFuncAlgebra₃ k F h
  exact IsScalarTower.of_algebraMap_eq fun c => ((RatFuncEmbedding₃ k F h).commutes c).symm

end FunctionFieldComparison
end K
end PadicSections

namespace PadicSections
namespace K
namespace FunctionFieldComparison
open B Polynomial
variable (k F : Type) [Field k] [Field F] [Algebra k F]

theorem ratFuncAlgebra_isAlgebraic (h : IsFunField k F) :
    @Algebra.IsAlgebraic (RatFunc k) F _ _ (RatFuncAlgebra₃ k F h) := by
  let _ := RatFuncAlgebra₃ k F h
  set E := IntermediateField.adjoin k {ChosenTranscendental₂ k F h} with hEdef
  have hR : E = (RatFuncEmbedding₃ k F h).fieldRange := (ratFuncEmbedding_fieldRange k F h).symm
  have hmem : ∀ r : RatFunc k, RatFuncEmbedding₃ k F h r ∈ E := fun r => by
    rw [hR]; exact ⟨r, rfl⟩
  let f : RatFunc k →+* E := (RatFuncEmbedding₃ k F h).toRingHom.codRestrict E.toSubfield hmem
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [hR] at hy
    obtain ⟨r, rfl⟩ := hy
    exact ⟨r, rfl⟩
  have hE := (chosenTranscendental_spec k F h).2
  refine ⟨fun a => ?_⟩
  exact IsAlgebraic.of_ringHom_of_comp_eq (f := f) (g := RingHom.id F)
    (hE.isAlgebraic a) hf Function.injective_id (by ext r; rfl)

end FunctionFieldComparison
end K
end PadicSections

namespace PadicSections
namespace K
namespace FunctionFieldComparison
open B Polynomial
variable (k F : Type) [Field k] [Field F] [Algebra k F]

theorem ratFuncAlgebra_finiteDimensional (h : IsFunField k F) :
    @FiniteDimensional (RatFunc k) F _ _ (RatFuncAlgebra₃ k F h).toModule := by
  let _ := RatFuncAlgebra₃ k F h
  have _ := ratFuncAlgebra_isScalarTower k F h
  have _ := ratFuncAlgebra_isAlgebraic k F h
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

end FunctionFieldComparison
end K
end PadicSections
