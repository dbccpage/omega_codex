import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.ConstantAlgebraFractions

noncomputable section

namespace PadicSections.G.Mv

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

theorem exists_common_independent_family (F₀ : Subfield F) (L : IntermediateField K Ω) {n : ℕ} (w : Fin n → F)
    (hw : ∀ i, IsConstantCombination F₀ L (w i)) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → F) (c : Fin n → ι → Ω), (∀ x, v x ∈ F₀) ∧
      LinearIndependent K v ∧ (∀ i x, c i x ∈ L) ∧
      ∀ i, w i = ∑ x, algebraMap Ω F (c i x) * v x := by
  classical
  choose m f c hf hc hwe using hw
  let g : (Σ i, Fin (m i)) → F := fun q => f q.1 q.2
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K (Set.range g)
  have hbfin : b.Finite := (Set.finite_range g).subset hbS
  letI : Fintype b := hbfin.fintype
  have hmem : ∀ q, g q ∈ Submodule.span K (Set.range (Subtype.val : b → F)) := by
    intro q
    rw [Subtype.range_coe, hspan]
    exact Submodule.subset_span ⟨q, rfl⟩
  choose κ hκ using fun q => (Submodule.mem_span_range_iff_exists_fun K).1 (hmem q)
  have hfl : ∀ i l, f i l = ∑ x : b, κ ⟨i, l⟩ x • (x : F) := fun i l => (hκ ⟨i, l⟩).symm
  refine ⟨b, inferInstance, Subtype.val,
    fun i x => ∑ l : Fin (m i), c i l * algebraMap K Ω (κ ⟨i, l⟩ x), ?_, hli, ?_, ?_⟩
  · intro x
    obtain ⟨q, hq⟩ := hbS x.2
    rw [← hq]
    exact hf q.1 q.2
  · intro i x
    exact L.sum_mem fun l _ => L.mul_mem (hc i l) (L.algebraMap_mem _)
  · intro i
    rw [hwe i]
    simp_rw [hfl, Finset.mul_sum, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K Ω F, map_mul, mul_assoc]

end PadicSections.G.Mv
