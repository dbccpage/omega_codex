import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.UnitCombination

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem algebraMap_mem_span_basis_image
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    {ι : Type} (b : Module.Basis ι k L) (l : L) :
    algebraMap L F l ∈ Submodule.span κ (Set.range fun i => algebraMap L F (b i)) := by
  rw [show algebraMap L F l = algebraMap L F (Finsupp.linearCombination k b (b.repr l)) by
    rw [b.linearCombination_repr]]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, hcomp, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem mem_span_basis_image_of_mem_closure
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    {ι : Type} (b : Module.Basis ι k L) (x : F)
    (hx : x ∈ Subring.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F))) :
    x ∈ Submodule.span κ (Set.range fun i => algebraMap L F (b i)) := by
  set M := Submodule.span κ (Set.range fun i => algebraMap L F (b i)) with hM
  have hMM : M * M ≤ M := by
    rw [hM, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    show algebraMap L F (b i) * algebraMap L F (b j) ∈ _
    rw [← map_mul]
    exact algebraMap_mem_span_basis_image hcomp b _
  have hA : x ∈ Algebra.adjoin κ (Set.range (algebraMap L F)) := by
    have hle : Subring.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) ≤
        (Algebra.adjoin κ (Set.range (algebraMap L F))).toSubring := by
      rw [Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact Algebra.subset_adjoin ⟨a, rfl⟩
      · exact Subalgebra.algebraMap_mem _ c
    exact hle hx
  refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => ?_) (fun y z _ _ hy hz => M.add_mem hy hz)
    (fun y z _ _ hy hz => hMM (Submodule.mul_mem_mul hy hz)) hA
  · obtain ⟨l, rfl⟩ := hy
    exact algebraMap_mem_span_basis_image hcomp b l
  · rw [Algebra.algebraMap_eq_smul_one]
    refine M.smul_mem r ?_
    rw [← map_one (algebraMap L F)]
    exact algebraMap_mem_span_basis_image hcomp b 1

theorem exists_eq_div_basis_combination
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (htop : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤)
    {ι : Type} (b : Module.Basis ι k L) (f : F) :
    ∃ p q : ι →₀ κ, f = (p.sum fun i a => algebraMap κ F a * algebraMap L F (b i)) /
      (q.sum fun i a => algebraMap κ F a * algebraMap L F (b i)) := by
  have hf : f ∈ Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) := by
    rw [htop]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hf
  obtain ⟨p, hp⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_basis_image_of_mem_closure hcomp b y hy)
  obtain ⟨q, hq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_basis_image_of_mem_closure hcomp b z hz)
  refine ⟨p, q, ?_⟩
  rw [← hp, ← hq]
  simp only [Algebra.smul_def]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
