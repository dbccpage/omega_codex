import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Bijections
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Main

theorem GeneralLinearForms.KunzeStein.final (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : GeneralLinearForms.KunzeStein.Plain K ∧ GeneralLinearForms.MultOne.Bijections K :=
  let ⟨⟨_, _, a, _, _, p⟩, _⟩ := GeneralLinearForms.MainTheorems₃.all_number_fields_of_transfers t
  ⟨plain_of formItself K (a.ramanujan K).1.1,
    MultOne.bijections (fun n hn => (MultOne.multiplicityOne K n hn).2.1) (p.covers K).2.2.2 fun ℓ _ => ((Reciprocity.almostEverywhere t K).2 ℓ).2⟩
