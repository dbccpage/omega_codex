import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Submodularity
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
namespace C
theorem deg2 : DegreeSupermodularNorthcott := fun K _ _ N x =>
  ⟨(deg_bot_and_submodular deg1 K N x).1, (deg_bot_and_submodular deg1 K N x).2, fun k c => finite_setOf_finrank_eq_and_le_deg deg1 K N x k c⟩
def smoothCutoffProfile (t : ℝ) : ℝ := 1 - Real.smoothTransition (2 * t)
theorem prof_smoothCutoffProfile : IsCutoffProfile smoothCutoffProfile where
  sm := contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  one t ht := by
    simp only [smoothCutoffProfile]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  zero t ht := by
    simp only [smoothCutoffProfile]
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  anti a b hab := by
    simp only [smoothCutoffProfile]
    have := Real.smoothTransition.monotone (show 2 * a ≤ 2 * b by linarith)
    linarith
theorem exists_prof₂ : ∃ χ, IsCutoffProfile χ := ⟨smoothCutoffProfile, prof_smoothCutoffProfile⟩
end C
end TwistedTraceFormula
