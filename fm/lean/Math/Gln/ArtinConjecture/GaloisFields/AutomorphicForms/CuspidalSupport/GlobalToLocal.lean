import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalSupport.LocalVanishing
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
def GlobalToLocalNonvanishing : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → Tree → SatakeG →
  ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x (f : RamanujanSelberg.G k r → ℂ)
    (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (t : RamanujanSelberg.Pl k → Fin r → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ))
    (l : UnitaryConverseTheorem.Lev r) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (l.m i))) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    (H H' : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → R.B.E)) (sz : Fin l.β.r → ℂ) (v : RamanujanSelberg.Pl k),
    RamanujanSelberg.IsAdelicModelComparison e → IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → MinimalModuleData Z Sg x f e t V →
    IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) R.B H → IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) R.B H' →
    (∀ φ ∈ V.map (LinearMap.funLeft ℂ ℂ e.symm), ∀ y g,
      H' φ (UnitaryConverseTheorem.B.SplitCentreHom k l (.ofAdd y) * g) = exp (∑ i, sz i * y i) • H' φ g) →
    ∀ ψ ∈ V, H' (LinearMap.funLeft ℂ ℂ e.symm ψ) ≠ 0 →
    ∃ T : (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] (AutomorphicComparison.GLv (Fin r) v → ⨂[ℂ] i, (AutomorphicRepresentationsGL.reidx (l.e i).toEquiv ((ρ i).loc v)).Y),
      (∀ φ ∈ V, T φ ∈ l.I ρ (zOf k l sz) v) ∧
      (∀ φ ∈ V, ∀ h : (lf v).G r, T (fun g => φ (g * RamanujanSelberg.finitePlaceEmbedding v h)) = SymplecticTransfer.rt h (T φ)) ∧ T ψ ≠ 0

theorem equivariantMapNonvanishing_of_local (hL : GlobalToLocalNonvanishing) (hI : InducedEmbedsInLocalComponent) : EquivariantMapNonvanishing := by
  intro hIn hFO hSubgroupTreeOfCharts hSat a ε rec hLL k _ _ r Z hr Sg x S f e t V l ρ R H H' sz v σ σ' he hG hE hf hD hHV hHV'
    hexp hX hv hSP hDu ψ hψ hne
  obtain ⟨T, hTI, hTe, hT0⟩ := hL hIn hFO hSubgroupTreeOfCharts hSat k r Z hr Sg x f e t V l ρ R H H' sz v he hG hE hf hD hHV hHV'
    hexp ψ hψ hne
  obtain ⟨Λ, hΛe, hΛi⟩ := hI hIn hFO hSubgroupTreeOfCharts hSat a ε rec hLL k r Z hr Sg x S f e t V l ρ R H H' sz v σ σ' he hG hE hf
    hD hHV hHV' hexp hX hv hSP hDu
  refine ⟨Λ.comp T, fun h0 => hT0 (hΛi _ (hTI ψ hψ) h0), fun φ hφ h => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [hTe φ hφ h, hΛe _ (hTI φ hφ) h]

theorem cuspidalSupport_of_globalToLocal (hL : GlobalToLocalNonvanishing) (hI : InducedEmbedsInLocalComponent) : ArtinGalois.ConditionalImplications.SecondClauseOfDerivativeCommutation :=
  cuspidalSupport_of_equivariantMap (equivariantMapNonvanishing_of_local hL hI)
end ArtinGalois.AutomorphicHeckeAnalysis
