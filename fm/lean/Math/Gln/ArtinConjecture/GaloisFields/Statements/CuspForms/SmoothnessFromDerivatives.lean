import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.ModerateGrowthBounded
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CuspBoundSmoothness
open DworkFamily.St
def SmoothOfDerivativesAndLevel : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N)
  (F : RamanujanSelberg.G k N → ℂ), RamanujanSelberg.IsAdelicModelComparison e →
  (∃ U : Set (RamanujanSelberg.G k N), IsOpen U ∧ (1 : RamanujanSelberg.G k N) ∈ U ∧ ∀ u ∈ U, ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound.HasTrivialInfiniteComponents u → ∀ g, F (g * u) = F g) →
  ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound.IsSmoothUniformModerateGrowth F → UnitaryConverseTheorem.A.Sm fun g => F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG g))
def CuspBdOf : Prop := SmoothOfDerivativesAndLevel → ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound.CuspBd
end ArtinGalois.AutomorphicHeckeAnalysis.CuspBoundSmoothness
