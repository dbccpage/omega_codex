import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SpanOfConstants

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

theorem constantExtensionLinearIndependent_holds : ConstantExtensionLinearIndependent := by
  intro ka K ka' K' _ _ _ _ _ _ _ _ _ m bl hK hC hm J v hv
  obtain ⟨hfr, hfd, hdeg⟩ := constantExtension_finrank_eq ka K ka' K' m bl hK hC hm
  obtain ⟨hcard, -, hc, hcl, -⟩ := hC
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
  haveI : Finite ka' := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  haveI : FiniteDimensional ka ka' := Module.Finite.of_finite
  let α := Module.finBasis ka ka'
  let w : Fin (Module.finrank ka ka') → K' := fun j => algebraMap ka' K' (α j)
  have hι : ∀ (r : ka) (z : ka'), algebraMap ka' K' (r • z) = (algebraMap ka K r) • algebraMap ka' K' z := by
    intro r z
    rw [Algebra.smul_def r z, map_mul, ← hc, Algebra.smul_def (algebraMap ka K r)]
  have hexp : ∀ z : ka', algebraMap ka' K' z = ∑ j, (algebraMap ka K (α.repr z j)) • w j := by
    intro z
    conv_lhs => rw [← α.sum_repr z]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hι _ _
  have hspan : ⊤ ≤ Submodule.span K (Set.range w) := by
    rw [← span_range_constants_eq_top (ka := ka) hcl, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    rw [hexp z]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hw : LinearIndependent K w :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by rw [Fintype.card_fin, hfr, hdeg])
  rw [linearIndependent_iff'] at hv hw ⊢
  intro s c hsum i hi
  have h1 : ∑ j, (∑ l ∈ s, α.repr (c l) j • v l) • w j = 0 := by
    rw [← hsum]
    have : ∀ l ∈ s, c l • algebraMap K K' (v l) = ∑ j, (α.repr (c l) j • v l) • w j := by
      intro l _
      rw [Algebra.smul_def, hexp, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, Algebra.algebraMap_eq_smul_one]
      simp only [Algebra.smul_def, map_mul, map_one, mul_one]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_smul]
  have h2 : ∀ j, ∑ l ∈ s, α.repr (c l) j • v l = 0 := fun j =>
    hw Finset.univ _ h1 j (Finset.mem_univ j)
  have h3 : ∀ j, α.repr (c i) j = 0 := fun j => hv s _ (h2 j) i hi
  have : c i = ∑ j, α.repr (c i) j • α j := (α.sum_repr (c i)).symm
  rw [this]
  exact Finset.sum_eq_zero fun j _ => by rw [h3 j, zero_smul]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
