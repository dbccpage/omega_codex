import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Assembly
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Main
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Main
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Towers
import Gln.ArtinConjecture.AllFields.GammaSpaces.Equivariant.Trace
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Main
import Gln.ArtinConjecture.AllFields.Assembly.OrdinarySupport
import Gln.ArtinConjecture.AllFields.Assembly.Support.Main
import Gln.ArtinConjecture.AllFields.Assembly.OrdinaryHomologyPatched
namespace ArtinAllFields.Top
open ArtinSoluble
section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {κ : Pat.KroneckerClassFamily E W}

theorem traceCongruence (odd : p ≠ 2) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] : Tr.TraceCongruence p k :=
  Tr.TraceOperator.congruence (GammaSpaceModel.traceOperator p k odd) odd

theorem isReal (s : κ.Std) : CyclicPatchedModules.IsReal (Pat.real κ) (Pat.real κ).toEnds.theory :=
  (Pat.real_imports (κ := κ) s).isReal (GaloisLifts.HasLadders.hasTowers s.hasLadders (Pat.real_imports (κ := κ) s)) traceCongruence

theorem partIII (s : κ.Std) : (Pat.real κ).toEnds.theory.EisensteinDivisorTheorem := Theory.partIII (isReal s).partI (isReal s).partII (isReal s).moves
end

theorem supported : Supported := supported_of fun p _ E odd => by
  obtain ⟨W, _, _, _, κ, ⟨s⟩⟩ := Pat.exists_std (E := E) odd
  have R := isReal s
  exact ⟨Pat.OO W, inferInstance, inferInstance, Pat.real κ, _, R.partI, partIII s, sees R.imports R.partI R.gives, enters κ⟩
end ArtinAllFields.Top
