import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SplittingOfPlaces
import Gln.AnabelianGeometry.Foundations.Curves.GeometricFunctionField.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

theorem finrank_riemannRochSpace_conorm_eq {ka K ka' K' : Type} [Field ka] [Field K] [Algebra ka K] [Field ka']
    [Field K'] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K']
    (hc : ∀ a, algebraMap K K' (algebraMap ka K a) = algebraMap ka' K' (algebraMap ka ka' a))
    (hI : ∀ (J : Type) (v : J → K), LinearIndependent ka v →
      LinearIndependent ka' fun j => algebraMap K K' (v j))
    (D : HDiv ka K) (D' : HDiv ka' K') [FiniteDimensional ka (LSp D)]
    (hE : LSp D' = Submodule.span ka' (algebraMap K K' '' (LSp D : Set K))) :
    FiniteDimensional ka' (LSp D') ∧ Module.finrank ka' (LSp D') = Module.finrank ka (LSp D) := by
  let b := Module.finBasis ka (LSp D)
  let v : Fin (Module.finrank ka (LSp D)) → K := fun i => (b i : K)
  have hv : LinearIndependent ka v := b.linearIndependent.map' (LSp D).subtype (Submodule.ker_subtype _)
  have hw := hI _ v hv
  have hsp : Submodule.span ka' (Set.range fun i => algebraMap K K' (v i)) =
      Submodule.span ka' (algebraMap K K' '' (LSp D : Set K)) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, (b i).2, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hrep := b.sum_repr ⟨f, hf⟩
      have hf' : f = ∑ i, b.repr ⟨f, hf⟩ i • v i := by
        have := congrArg Subtype.val hrep
        rw [Submodule.coe_sum] at this
        simpa [v] using this.symm
      rw [hf', map_sum]
      apply Submodule.sum_mem
      intro i _
      have : algebraMap K K' (b.repr ⟨f, hf⟩ i • v i) =
          algebraMap ka ka' (b.repr ⟨f, hf⟩ i) • algebraMap K K' (v i) := by
        rw [Algebra.smul_def, map_mul, hc, Algebra.smul_def]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hE, ← hsp]
  refine ⟨FiniteDimensional.span_of_finite ka' (Set.finite_range _), ?_⟩
  rw [finrank_span_eq_card hw, Fintype.card_fin]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
