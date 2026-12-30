import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
theorem doubleCosetMass_lemma_holds : DoubleCosetMass.RationalSolutionsSpan := by
  intro X I Om _ _ _ r f hf
  let b := Module.Basis.ofVectorSpace ℚ Om
  have e : f = ∑ j ∈ Finset.univ.biUnion (fun x => (b.repr (f x)).support),
      b j • fun x => ((b.repr (f x) j : ℚ) : Om) := by
    funext x
    rw [Finset.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (f x), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun x => (b.repr (f x)).support) (Finset.mem_univ x))
      (fun i (a : ℚ) => a • b i)
      (fun _ _ => zero_smul _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.smul_def, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun x => b.repr (f x) j, fun i => ?_, rfl⟩)
  have h := congrArg (b.coord j) (hf i)
  rw [map_sum, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Rat.smul_def, map_smul]
  rfl
end PadicSections.G.FunctionFieldLanglands.B2
