import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalSupport.EigenfunctionSpan
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
def EquivariantMapNonvanishing : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → Tree → SatakeG →
  AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x S (f : RamanujanSelberg.G k r → ℂ)
    (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (t : RamanujanSelberg.Pl k → Fin r → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ))
    (l : UnitaryConverseTheorem.Lev r) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (l.m i))) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    (H H' : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → R.B.E)) (sz : Fin l.β.r → ℂ)
    (v : RamanujanSelberg.Pl k) (σ σ' : LocalCorrespondence.Irr (lf v) r),
    RamanujanSelberg.IsAdelicModelComparison e → IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → MinimalModuleData Z Sg x f e t V →
    IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) R.B H → IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) R.B H' →
    (∀ φ ∈ V.map (LinearMap.funLeft ℂ ℂ e.symm), ∀ y g,
      H' φ (UnitaryConverseTheorem.B.SplitCentreHom k l (.ofAdd y) * g) = exp (∑ i, sz i * y i) • H' φ g) →
    IsDatumOfIsobaricSum Sg r S x → v ∈ Sg → IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' →
    ∀ ψ ∈ V, H' (LinearMap.funLeft ℂ ℂ e.symm ψ) ≠ 0 → ∃ Θ : (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] σ'.V, Θ ψ ≠ 0 ∧
      ∀ φ ∈ V, ∀ h : (lf v).G r, Θ (fun g => φ (g * RamanujanSelberg.finitePlaceEmbedding v h)) = σ'.π h (Θ φ)

theorem CAF2_of_equivariantMapNonvanishing (hV : EquivariantMapNonvanishing) (hD : KillsDerivativeOfKills) : ArtinGalois.BaseChangeLemmaOfInputs.AutomorphicFormReductionTwo := by
  intro hIn hFO hSubgroupTreeOfCharts hSat hMod hAFa hAFb
  unfold EigenfunctionFinitePlaceAlt
  intro a ε rec hL k _ _ r Z hr Sg x S f β v U σ σ' s c τ hG hE hf hX hv hSP hDu hTβ hUo hUc hc β' hTβ' hβ'U heq
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k r
  obtain ⟨t, V, ht, hx, hfV, hMU, hcl, hmin⟩ := hMod k r Z hr Sg x f e he hG hE hf
  have hD' : MinimalModuleData Z Sg x f e t V := ⟨ht, hx, hfV, hMU, hcl, hmin⟩
  obtain ⟨l, ρ, R, H, hHV, -⟩ := hAFa k r Sg t _ hr hMU
  obtain ⟨sz, H', hHV', hexp⟩ := hAFb k r Sg t _ l ρ R H hr ht hMU hHV
  have hφV : Z.R β' f ∈ V := (hcl f hfV).2.2 β' hTβ' hE
  have hφU := ArtinGaloisProofs.EigenfunctionModule.rinv Z v U β' f hβ'U
  have hrt : ∀ y, (fun g => Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) ∈ V := fun y =>
    ArtinGaloisProofs.EigenfunctionModule.rightTranslate_mem_of_module e V hMU _ hφV _
  have hsum : (fun g => ∑ y ∈ s, c y * Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) =
      ∑ y ∈ s, c y • (fun g => Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) := by
    funext g; simp [Finset.sum_apply]
  have hψV : (fun g => ∑ y ∈ s, c y * Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) ∈ V := by
    rw [hsum]; exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hrt y)
  have h0 : H' (LinearMap.funLeft ℂ ℂ e.symm (fun g => ∑ y ∈ s, c y * Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y))) = 0 := by
    by_contra hne
    obtain ⟨Θ, hΘ0, hΘ⟩ := hV hIn hFO hSubgroupTreeOfCharts hSat a ε rec hL k r Z hr Sg x S f e t V l ρ R H H' sz v σ σ'
      he hG hE hf hD' hHV hHV' hexp hX hv hSP hDu _ hψV hne
    apply hΘ0
    rw [hsum, map_sum]
    simp only [map_smul, hΘ _ hφV]
    refine hc _ fun u hu => ?_
    rw [← hΘ _ hφV u]
    congr 1
    funext g
    exact hφU u hu g
  exact moduleMinimality_of_killsDerivative hD hIn hSubgroupTreeOfCharts hSat k r Z hr Sg x f e t V l R.B H' _ β τ he hG hE hf hD' hHV' hψV h0 hTβ heq

theorem cuspidalSupport_of_equivariantMap (hV : EquivariantMapNonvanishing) : ArtinGalois.ConditionalImplications.SecondClauseOfDerivativeCommutation := by
  unfold ArtinGalois.ConditionalImplications.SecondClauseOfDerivativeCommutation
  intro hH
  exact CAF2_of_equivariantMapNonvanishing hV (killsDerivative_of_commutes hH)
end ArtinGalois.AutomorphicHeckeAnalysis
