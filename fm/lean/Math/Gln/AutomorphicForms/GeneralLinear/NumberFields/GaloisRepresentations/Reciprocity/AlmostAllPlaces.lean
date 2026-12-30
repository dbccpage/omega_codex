import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.PartialFromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Statement
import Gln.GaussianModel.FiniteCovers.Main

open Filter RamanujanSelberg
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link
open FiniteCoverTheory.Statement (IsWeil IsCompatible IsAdic polynomial)

theorem weak_of_result (h : MainTheorems₃.PartialAllNumberFieldsTheorem) (K : Type) [Field K] [NumberField K] : Weak K := by
  obtain ⟨-, -, An, R, A, P⟩ := h
  obtain ⟨L, _, _, Θ, Z, N, ι, hE, hA, hI⟩ := P.group
  obtain ⟨-, -, hw, hc⟩ := P.covers K
  obtain ⟨⟨Λ⟩, -⟩ := hc.group L Θ Z N hE hA
  have W := (hw hE hA hI Λ).2
  have c : ∀ α d a, Algebraic α d a ↔ IsWeil α a ∧ IsCompatible α d a := fun α d a =>
    (W α d a).symm.trans (FiniteCoverTheory.Main.reciprocity hE hA hI K Λ d a α)
  refine ⟨c, fun α d a ℓ _ => ⟨fun h => ?_, fun h => (W α d a).1 (FiniteCoverTheory.Main.one_prime hE hA hI K Λ d a ℓ α h.1 h.2)⟩, fun α d a σ h => ?_, fun α d a ℓ _ h h' => ?_⟩
  · obtain ⟨w, E, P, hE, hP, hr⟩ := (c α d a).1 h
    exact ⟨w, E, P, hE, hP, hr ℓ⟩
  · obtain ⟨ρ, h1, h2⟩ := (W α d a).2 h
    obtain ⟨ρ', α', h3, h4, h5⟩ := FiniteCoverTheory.Main.conjugates hE hA hI K Λ d a ρ α σ h1 h2
    exact ⟨α', (W α' d a).1 ⟨ρ', h3, h4⟩, h5⟩
  · obtain ⟨Y, u, -, s, i⟩ := (W α d a).1 (FiniteCoverTheory.Main.one_prime hE hA hI K Λ d a ℓ α h h')
    choose l i w using i
    obtain ⟨wa, e⟩ := (An.systems K).sat Y α ⟨u, s⟩
    obtain ⟨T, hT⟩ := (An.riemann K).2.1 α l wa ⟨Y, s, i⟩
    exact ⟨(An.systems K).ex α wa, s.mono fun v => e v _, l, T, ⟨Y, s, i⟩, w, hT⟩

theorem weak (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : Weak K := weak_of_result (MainTheorems₃.partial_all_number_fields_of_transfers t) K

end GeneralLinearForms.Reciprocity
