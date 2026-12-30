import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem idem (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (ψ : SpecialFibreComponents E) :
    ∃ e : IntegersTensorAinf E, IsIdempotentElem e ∧ PadicHodge.red ψ e = 1 ∧ ∀ ψ', ψ' ≠ ψ → PadicHodge.red ψ' e = 0 := by
  obtain ⟨e, he, h⟩ := PadicHodge.O.ex_idem ψ
  exact ⟨e, he, (h ψ).trans (if_pos rfl), fun ψ' hne => (h ψ').trans (if_neg hne)⟩
end ThetaMeasures.Left
