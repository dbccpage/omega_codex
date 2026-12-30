import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TensorProductDomain

namespace PadicSections.G.LtL_X0_Ex

open TensorProduct

theorem exists_ext (κ F K : Type) [Field κ] [Field F] [Field K] [Algebra κ F] [Algebra κ K]
    [IsAlgClosed κ] : ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra F L),
      PadicSections.V.IsConstantFieldExtension κ F K L ∧ ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c) := by
  classical
  have hD : IsDomain (F ⊗[κ] K) := PadicSections.G.LtL_X0_Df.isDomain_field
  let L := FractionRing (F ⊗[κ] K)
  let iL : F ⊗[κ] K →+* L := algebraMap (F ⊗[κ] K) L
  have iLi : Function.Injective iL := IsFractionRing.injective (F ⊗[κ] K) L
  let jK : K →+* L := iL.comp (Algebra.TensorProduct.includeRight : K →ₐ[κ] F ⊗[κ] K).toRingHom
  let jF : F →+* L := iL.comp (Algebra.TensorProduct.includeLeft : F →ₐ[κ] F ⊗[κ] K).toRingHom
  let aK : Algebra K L := jK.toAlgebra
  let aF : Algebra F L := jF.toAlgebra
  have hK : ∀ k, algebraMap K L k = iL (1 ⊗ₜ k) := fun k => rfl
  have hF : ∀ f, algebraMap F L f = iL (f ⊗ₜ 1) := fun f => rfl
  have htm : ∀ f k, iL (f ⊗ₜ k) = algebraMap K L k * algebraMap F L f := by
    intro f k; rw [hK, hF, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  refine ⟨L, inferInstance, aK, aF, ⟨?_, ?_⟩, ?_⟩
  ·
    rw [eq_top_iff]
    intro x _
    set M := IntermediateField.adjoin K (Set.range (algebraMap F L))
    have himg : ∀ t : F ⊗[κ] K, iL t ∈ M := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact M.zero_mem
      | tmul f k =>
        rw [htm]
        exact M.mul_mem (M.algebraMap_mem k) (IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩)
      | add a b ha hb => rw [map_add]; exact M.add_mem ha hb
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (F ⊗[κ] K)) x
    show IsLocalization.mk' L a s ∈ M
    rw [IsFractionRing.mk'_eq_div]
    exact M.div_mem (himg a) (himg s)
  ·
    intro s hs
    rw [linearIndependent_iff']
    intro t g hg i hi
    have hsum : iL (∑ x ∈ t, (x : F) ⊗ₜ[κ] g x) = 0 := by
      rw [map_sum]
      simpa [htm, Algebra.smul_def] using hg
    have h0 : ∑ x ∈ t, (x : F) ⊗ₜ[κ] g x = 0 := by
      apply iLi; rw [hsum, map_zero]
    have h1 : ∑ x ∈ t, g x • ((1 : K) ⊗ₜ[κ] (x : F)) = 0 := by
      have := congrArg (TensorProduct.comm κ F K) h0
      simpa [map_sum, TensorProduct.smul_tmul'] using this
    have hli := Module.Flat.linearIndependent_one_tmul (S := K) hs
    exact linearIndependent_iff'.mp hli t g h1 i hi
  · intro c
    rw [hK, hF]; congr 1
    simp only [Algebra.algebraMap_eq_smul_one]
    exact TensorProduct.smul_tmul _ _ _

end PadicSections.G.LtL_X0_Ex
