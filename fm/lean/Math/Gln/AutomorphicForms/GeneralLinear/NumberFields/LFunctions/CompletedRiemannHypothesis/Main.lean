import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ExactLifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsConditional
import Gln.GaussianModel.AllRanks.Main

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

theorem whole : Main.Everywhere ℚ → ∀ (K : Type) [Field K] [NumberField K], Main.Unramified K → WeakInduction ℚ K →
    CompletedRiemannHypothesisSystems K ∧ CompletedRiemannHypothesisForms K ∧ (Main.Products K → CompletedRiemannHypothesisPairs K) ∧ (ExactLifts K → CompletedRiemannHypothesisLifts K) :=
  joinWhole FormsOfAllRanks.Main.riemannHypothesis FormsOfAllRanks.Main.rankOne

theorem wholeAll_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) (hI : FormsAsCovers.Summit.Tempered.KnownAtInfinity)
    (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms) (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (hC : FormsAsCovers.Statement.Complete Q)
    (hB : FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ)) (t : AllWeakTransfers) (K : Type) [Field K] [NumberField K] :
    CompletedRiemannHypothesisSystems K ∧ CompletedRiemannHypothesisForms K ∧ CompletedRiemannHypothesisPairs K ∧ CompletedRiemannHypothesisLifts K :=
  have ev := ((joinAll_of H hI Q F hK hC hB K).2 t).1.1
  have w := whole ((joinAll_of H hI Q F hK hC hB ℚ).2 t).1.1 K (G.ur ev) (t ℚ K).1
  ⟨w.1, w.2.1, w.2.2.1 ev.2.2.1, w.2.2.2 ((joinExact_of H hI Q F hK hC hB).2.2.2.2 t K)⟩

end GeneralLinearForms.Link
