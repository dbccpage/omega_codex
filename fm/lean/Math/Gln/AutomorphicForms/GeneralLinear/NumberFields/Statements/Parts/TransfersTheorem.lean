import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.TransfersStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsConditional
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.FromEveryForm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CriticalLineZeros
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.WeakTransfers

namespace GeneralLinearForms.Link

theorem seamedBare : ConsequencesOfTransfers := fun t =>
  have ⟨p, w⟩ := AdelicTransferComparison.toBoth t
  have h := GeneralLinearForms.main.2.2.2.1 p w
  ⟨h.1, fun K _ _ => ⟨(h.2 K).1, (h.2 K).2.1, (lineTransfers p w K).1, (lineTransfers p w K).2, (h.2 K).2.2.2⟩⟩

theorem consequencesOfTransfersAndLists_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : ConsequencesOfTransfersAndLists :=
  fun t hI Q F hK hC hB K _ _ =>
    have w := (AdelicTransferComparison.toBoth t).2
    have a := joinAll_of H hI Q F hK hC hB K
    have b := joinInf_of H hI Q F hK hC hB K
    have a1 := a.1 (w ℚ K).1 (w ℚ K).2
    have b1 := b.1 (w ℚ K).1 (w ℚ K).2
    ⟨a1.1, a1.2, (a.2 w).1, (a.2 w).2.1, (a.2 w).2.2, b1.1, b1.2.1, b1.2.2, b.2 w⟩

end GeneralLinearForms.Link
