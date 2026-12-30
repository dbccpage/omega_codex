import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.SmoothVectors
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def PiMod : Prop := ∀ {B : Base} (D : Datum B) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), Sph f.φ → UnitaryTraceFormula.RegAlg f →
  ∃ (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)), RamanujanSelberg.IsAdelicModelComparison e ∧ Pi.Unitary ∧
    ArtinGalois.AutomorphyLiftingGlobalData.Rel e (hn ▸ f.φ) Pi
def PiLoc : Prop := ∀ (n : ℕ) (k : Fin n → ℤ) (u : Fin n → ℂ),
  (∀ t : GL (Fin n) ℂ, t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) → (∀ a b, a ≠ b → t.val a b = 0) →
    ∀ F ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (k i) (u i)), F t = (∏ a, (t.val a a) ^ (k a)) * F 1) ∧
  ∀ W : Submodule ℂ (GL (Fin n) ℂ → ℂ), W ≤ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (k i) (u i)) →
    FiniteDimensional ℂ W → (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ∀ F ∈ W, (fun g => F (g * t)) ∈ W) → W ≠ ⊥ → ∃ F ∈ W, F 1 ≠ 0
def PiFrobOf : Prop := PiMod → PiLoc → PiFrob
def KFiniteSmoothOfModule : Prop := PiMod → KFiniteLevelVectorsSmooth
end ArtinGalois.HarmonicFormComparison
