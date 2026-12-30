import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem divisorEvalMul_holds (q : ℕ) : DivisorEvalMul.{u} q := by
  intro k F _ _ _ _ _ _ _ _ _ _ _ _ m a E E' hE hE'
  classical
  unfold DivisorValue
  refine Finsupp.prod_add_index (fun V _ => zpow_zero _) (fun V hV b₁ b₂ => ?_)
  have hne : PlaceValue₂ V a ≠ 0 := by
    rcases Finset.mem_union.1 hV with h | h
    · exact hE V (Finsupp.mem_support_iff.1 h)
    · exact hE' V (Finsupp.mem_support_iff.1 h)
  exact zpow_add₀ hne b₁ b₂

end O
end PadicSections
