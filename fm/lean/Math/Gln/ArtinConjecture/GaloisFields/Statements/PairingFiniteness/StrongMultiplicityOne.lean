import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.PairingForms
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs
open ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness
open DworkFamily.St
def ProjectionTwistConductorBound : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ),
  0 < N → Sp.Adm Sg F → RamanujanSelberg.IsCuspForm F → ∃ (Q : ℝ) (c : RamanujanSelberg.Pl k → ℂ), (∀ w, c w ≠ 0) ∧
    ∀ π, PairsW F π → ∃ f : RamanujanSelberg.Form k, ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f ∧ f.n = N ∧ ArtinGalois.AutomorphicAnalyticInputs.cond f ≤ Q ∧
      ∀ w ∉ Sg, RamanujanSelberg.Sat w f.φ ((RamanujanSelberg.satR π w).map fun z => c w * z)
def StrongMultiplicityOneUnramified : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (f g : RamanujanSelberg.Form k), ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f →
  ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm g → ArtinGalois.Pair.Near f g → ∀ w a b, RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w g.φ b → a = b
def XPairFin : Prop := ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → StrongMultiplicityOneUnramified → ProjectionTwistConductorBound → PairFin
end ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs
