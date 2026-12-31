import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TensorProductDomain

noncomputable section

namespace PadicSections
namespace G

open TensorProduct

theorem constantFieldExtension_exists : BaseChangeFunctionFieldExists := by
  intro k L A _ _ _ _ _ _ _ hk hL hA hLA
  haveI := hk
  haveI : IsDomain (A ⊗[k] L) := isDomain_tensorProduct_of_isAlgClosed₂ k A L
  let F := FractionRing (A ⊗[k] L)
  let iF : A ⊗[k] L →+* F := algebraMap _ F
  letI iA : Algebra A F := inferInstance
  letI iL : Algebra L F := RingHom.toAlgebra (iF.comp
    (Algebra.TensorProduct.includeRight : L →ₐ[k] A ⊗[k] L).toRingHom)
  have hLF : ∀ x : L, algebraMap L F x = iF ((1 : A) ⊗ₜ x) := fun x => rfl
  have hAF : ∀ a : A, algebraMap A F a = iF (a ⊗ₜ (1 : L)) := fun a => by
    rw [IsScalarTower.algebraMap_apply A (A ⊗[k] L) F]; rfl
  refine ⟨F, inferInstance, iA, iL, hk, hL, hA, hLA, ?_, ?_, ?_⟩
  · intro c
    rw [hAF, hLF]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  · intro ι b hb
    have h1 : LinearIndependent A (fun i => (1 : A) ⊗ₜ[k] b i) :=
      Module.Flat.linearIndependent_one_tmul hb
    have h2 := h1.map' (IsScalarTower.toAlgHom A (A ⊗[k] L) F).toLinearMap
      (LinearMap.ker_eq_bot.2 (IsFractionRing.injective (A ⊗[k] L) F))
    exact h2
  · rw [eq_top_iff]
    intro x _
    obtain ⟨y, z, -, rfl⟩ := IsFractionRing.div_surjective (A := A ⊗[k] L) x
    have key : ∀ y : A ⊗[k] L, iF y ∈ IntermediateField.adjoin A (Set.range (algebraMap L F)) := by
      intro y
      induction y with
      | zero => simp
      | tmul a l =>
        have : iF (a ⊗ₜ l) = algebraMap A F a * algebraMap L F l := by
          rw [hAF, hLF, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [this]
        exact mul_mem (IntermediateField.algebraMap_mem _ a)
          (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
      | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
    exact div_mem (key y) (key z)

end G
end PadicSections
