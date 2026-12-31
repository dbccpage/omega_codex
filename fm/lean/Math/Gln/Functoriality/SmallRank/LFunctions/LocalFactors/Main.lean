import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.TubeRationality
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.IdealEigenvectors
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.ConeSum
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.RationalSeries
open Complex
namespace LocalFactorsTheory

theorem h_main (ς u : ℝ) (hu : 0 < u) : ∃ C T : ℝ, ∀ s : ℂ, |s.re| ≤ ς → T ≤ |s.im| →
    ‖cexp (s ^ 2) * (u : ℂ) ^ s‖ ≤ C * Real.exp (-s.im ^ 2 / 2) := by
  obtain ⟨C, hC⟩ := cpow_bdd hu (-ς) ς
  refine ⟨C * Real.exp (ς ^ 2), 0, fun s h _ => ?_⟩
  have h1 := hC s (abs_le.1 h).1 (abs_le.1 h).2
  have h2 : s.re ^ 2 ≤ ς ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  rw [norm_mul, mul_comm, mul_assoc, ← Real.exp_add, norm_exp]
  refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (by positivity) ((norm_nonneg _).trans h1)
  simp only [sq, mul_re] at *
  nlinarith [mul_self_nonneg s.im]

theorem s3_all : PartialLFunctionEntireBounded ∧ ContourShiftIdentity ∧ TubeRat ∧ IntertwiningDenominatorBound ∧ LaurentEntire ∧ SepConst ∧ CompIndep ∧
    IdealEigen ∧ MatBound ∧ ConeSum ∧ RatSeries ∧ MetaplecticLongRootLemma ∧ SelfAdjointIdempotentCoefficient ∧ UnitaryEquivOfSameMatrixCoefficient ∧ Spread :=
  ⟨partialL, contourShiftIdentity_holds, tubeRat, lemma33, laurentEntire, sepConst, compIndep, idealEigen, matBound,
    coneSum, ratSeries, mp2, idem, sameCoeff, spread⟩

end LocalFactorsTheory
