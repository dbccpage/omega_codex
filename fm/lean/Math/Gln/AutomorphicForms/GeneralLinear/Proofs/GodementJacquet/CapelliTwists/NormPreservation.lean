import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.ComplexCoordinate
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.FiniteCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.Twists
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.ReductionToRealGroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.NormPreservingTwist
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.ComplexPlaceCoordinate (fb fb_eq_ite_conj cz_pinf_eq_Psi ext_eq)
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U vl uv)
open GeneralLinearForms.GodementJacquet.RealDeterminantSmooth (smo_apply_mul_of_smoothAt cap_R)

theorem norm_conditionalTwist (P : Prop) (z : ℂ) : ‖fb P z‖ = ‖z‖ := by
  rw [fb_eq_ite_conj]; split_ifs
  · rfl
  · exact Complex.norm_conj z

variable {k : Type} [Field k] [NumberField k]

end GeneralLinearForms.GodementJacquet.NormPreservingTwist
