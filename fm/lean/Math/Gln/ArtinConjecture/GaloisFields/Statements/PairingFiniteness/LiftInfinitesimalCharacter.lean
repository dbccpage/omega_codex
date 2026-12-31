import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.LiftLevelConductor
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CuspFormLiftCompatibility
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs
def CuspFormLiftOfConductorCompat : Prop := ArtinGalois.AutomorphicAnalyticInputs.LevCond → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ → ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ),
  0 < N → Sp.Adm Sg F → RamanujanSelberg.IsCuspForm F → ∃ (Q : ℝ) (c : RamanujanSelberg.Pl k → ℂ), (∀ w, c w ≠ 0) ∧
    ∀ π, PairsW F π → ∃ f : RamanujanSelberg.Form k, ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f ∧ f.n = N ∧ ArtinGalois.AutomorphicAnalyticInputs.cond f ≤ Q ∧
      ∀ w ∉ Sg, RamanujanSelberg.Sat w f.φ ((RamanujanSelberg.satR π w).map fun z => c w * z)
end ArtinGalois.AutomorphicHeckeAnalysis.CuspFormLiftCompatibility
