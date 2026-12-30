import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Bijection
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.BrauerNesbitt
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.DirectSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.ChebotarevTraces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.StrongMultiplicityOne
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.IrreducibleParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.UnitaryToAlgebraic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.TateTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.CoefficientEmbeddings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.MotiveRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.AlgebraicConstituents

namespace GeneralLinearForms.Reciprocity

theorem steps (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) : Steps K j :=
  ⟨brauer_nesbitt₂, s_members t K, s_par t K, s_join K, s_tr K j, s_sum K ℓ, s_tate K ℓ, s_adic K ℓ, motiveRepresentation_holds K j, s_back t K j⟩

theorem almostEverywhere : AdelicTransferComparison.Transfers → AlmostEverywhere := fun t K _ _ =>
  ⟨weak t K, fun ℓ _ => ⟨SteinbergRankThree.Full.nonempty_ringEquiv ℓ, fun j => (steps t K j).bijection t⟩⟩

end GeneralLinearForms.Reciprocity
