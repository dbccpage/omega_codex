import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.LieAlgebra
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.ExponentialGeneration
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.DistinctRatios
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.RankThree
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.InvariantForm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.PrimeRank
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.TorusNormaliser
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.FiniteProjectiveGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.KleinList
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Groups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.SelfDual
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.SelfDualComposition

namespace GeneralLinearForms.Link.SatoTateGroupIdentification

theorem compact : Compact := fun Γ _ _ _ _ _ _ =>
  ⟨s_lie Γ, s_prime SatoTateComponents.s_ann Γ, fun μ _ _ => ⟨s_form μ s_gen (s_lie Γ), fun ρ h => ⟨tri_of_monomial Γ μ ρ h, exists_poles_and_tri μ ρ h⟩⟩⟩

theorem final : End := end_of (fun K _ _ => groups_of compact s_gen s_ratio s_three s_klein SatoTateComponents.burnsideZeros_forLie_holds K (SatoTateComponents.lacunary_iff_not_lieIrreducible K)) SatoTateComponents.final

theorem finalDual (K : Type) [Field K] [NumberField K] : EndDual K := dual_of s_dual s_lie s_gen final K

end GeneralLinearForms.Link.SatoTateGroupIdentification
