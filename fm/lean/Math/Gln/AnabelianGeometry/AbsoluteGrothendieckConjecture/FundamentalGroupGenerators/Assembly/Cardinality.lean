import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Statement

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
open Cardinal

theorem cardinalMk_padic_le_continuum (p : ℕ) [Fact p.Prime] : Cardinal.mk ℚ_[p] ≤ continuum := by
  have h1 : Cardinal.mk ℚ_[p] ≤ Cardinal.mk (CauSeq ℚ (padicNorm p)) := Cardinal.mk_quotient_le
  have h2 : Cardinal.mk (CauSeq ℚ (padicNorm p)) ≤ Cardinal.mk (ℕ → ℚ) := Cardinal.mk_subtype_le _
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [← Cardinal.power_def, Cardinal.mkRat, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]

theorem as_card : PadicAlgClCardContinuum := by
  intro p _
  apply le_antisymm
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
      (max_le (cardinalMk_padic_le_continuum p) aleph0_le_continuum)
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
