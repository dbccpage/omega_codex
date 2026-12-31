import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.LiftInfinitesimalCharacter
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CuspFormCharacterConductor
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs
def InfCharacterSumImaginary : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)), 0 < N → π.Unitary →
  (∑ τ : k →+* ℂ, (π.inf τ).sum).re = 0

def TwistConductorExponentBound : Prop := ArtinGalois.AutomorphicAnalyticInputs.LevCond → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ),
  ∀ hN : 0 < N, ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F → RamanujanSelberg.IsCuspForm F → ∃ B : RamanujanSelberg.Pl k → ℕ, ∀ π, PairsW F π →
    ∀ (t : ℝ) (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (ψ : RamanujanSelberg.GK k N → ℂ) (hC : RamanujanSelberg.IsCuspForm fun g => ψ (e g)), RamanujanSelberg.IsAdelicModelComparison e →
      ψ ∈ (π.twAbs ((t : ℂ) * Complex.I)).fin → ArtinGalois.Aut.Sph (fun g => ψ (e g)) →
        ∀ v ∈ Sg, ArtinGalois.AutomorphicAnalyticInputs.aExp (⟨N, hN, fun g => ψ (e g), hC⟩ : RamanujanSelberg.Form k) v ≤ B v

end ArtinGalois.AutomorphicHeckeAnalysis.CuspFormCharacterConductor
