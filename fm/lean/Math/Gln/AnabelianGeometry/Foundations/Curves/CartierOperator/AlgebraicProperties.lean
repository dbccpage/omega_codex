import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.LogarithmicDifferentials

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem functionField_charP {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (p : ℕ)
    [CharP K p] : CharP C.F p :=
  charP_of_injective_algebraMap (algebraMap K C.F).injective p

theorem cartierAlgebraicClauses_holds : CartierAlgebraicClauses := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hD
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := hU.1
  haveI : CharP C.F p := functionField_charP C p
  exact ⟨forall_cartier_pow_eq_neg_iterate Δ p hD.1 hD.2.1, cartier_add_semilinear_surjective Δ p hD.1 hD.2.1, cartier_eq_zero_iff_exact Δ p hD.1 hD.2.1,
    cartier_fixed_iff_logarithmic Δ p hD.1 hD.2.1⟩

end PadicSections.G.Mv
