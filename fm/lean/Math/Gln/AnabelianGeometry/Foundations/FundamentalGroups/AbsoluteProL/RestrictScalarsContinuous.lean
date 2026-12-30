import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.RestrictScalars
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedDescent.MaximalProLGalois

noncomputable section

namespace PadicSections
namespace G

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)

theorem absThreeBack_cont : Continuous (absThreeBack ka K l) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hEf, hEU⟩ := (krullTopology_mem_nhds_one_iff K (M ka K l) U).1 hU
  let b := Module.finBasis K E
  let t : Set (proL ka K l) := Set.range (fun i => ((b i : M ka K l) : proL ka K l))
  have hfin : Finite t := (Set.finite_range _).to_subtype
  have hG := isGalois_proL ka K l
  have hint : ∀ x ∈ t, IsIntegral (ConstantFieldCompositum₃ ka K) x := fun x _ => Algebra.IsIntegral.isIntegral x
  have hE' : FiniteDimensional (ConstantFieldCompositum₃ ka K) (IntermediateField.adjoin (ConstantFieldCompositum₃ ka K) t) :=
    IntermediateField.finiteDimensional_adjoin hint
  rw [Filter.mem_map]
  apply (krullTopology_mem_nhds_one_iff (ConstantFieldCompositum₃ ka K) (proL ka K l) _).2
  refine ⟨_, hE', ?_⟩
  intro g hg
  apply hEU
  have hg' := (mem_fixingSubgroup_iff _).1 hg
  have hb : ∀ i, absThreeBack ka K l g (b i : M ka K l) = (b i : M ka K l) := fun i =>
    hg' _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have h12 : ((absThreeBack ka K l g).toAlgHom.toLinearMap ∘ₗ E.val.toLinearMap) =
      E.val.toLinearMap := b.ext fun i => hb i
  apply (mem_fixingSubgroup_iff _).2
  intro y hy
  exact congrArg (fun f => f ⟨y, hy⟩) h12

end

end G
end PadicSections

end
