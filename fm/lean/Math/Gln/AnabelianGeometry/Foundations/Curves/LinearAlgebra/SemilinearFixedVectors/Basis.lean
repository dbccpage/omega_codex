import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.TorsionAsForms
import Gln.AnabelianGeometry.Foundations.Curves.LinearAlgebra.SemilinearFixedVectors.Span

noncomputable section

namespace PadicSections
namespace K

open Module

theorem langSemilinearFixedBasis_holds : LangSemilinearFixedBasis := by
  intro q k W _ _ _ _ ph hq hac hch hbij hsl
  have := hac
  have := hch
  classical
  have hspan := span_fixed_eq_top_of_semilinear_injective q hq ph hbij.1 hsl
  obtain ⟨B, hBF, hBspan, hBli⟩ := exists_linearIndependent k {w : W | ph w = w}
  have hsp : ⊤ ≤ Submodule.span k (Set.range ((↑) : B → W)) := by
    rw [Subtype.range_coe, hBspan, hspan]
  let bB := Module.Basis.mk hBli hsp
  let b := bB.reindex (bB.indexEquiv (Module.finBasis k W))
  have hb : ∀ i, ph (b i) = b i := by
    intro i
    have : (b i : W) ∈ B := by
      simp only [b, bB, Module.Basis.reindex_apply, Module.Basis.mk_apply]
      exact Subtype.mem _
    exact hBF this
  refine ⟨b, hb, ?_⟩
  intro v hv i
  have hsum : ∑ j, (b.repr v j ^ q - b.repr v j) • b j = 0 := by
    have h1 : ph v = ∑ j, b.repr v j ^ q • b j := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]; apply Finset.sum_congr rfl; intro j _; rw [hsl, hb]
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← h1, hv, b.sum_repr, sub_self]
  exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 b.linearIndependent) _ hsum i)

end K
end PadicSections
