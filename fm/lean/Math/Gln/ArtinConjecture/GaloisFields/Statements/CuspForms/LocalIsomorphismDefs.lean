import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
def MinimalModuleData {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
    (x : Dat k) (f : RamanujanSelberg.G k r → ℂ) (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (t : RamanujanSelberg.Pl k → Fin r → ℂ)
    (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) : Prop :=
  (∀ v i, t v i ≠ 0) ∧ (∀ v ∉ Sg, ∀ m, x v m = ∑ i, (t v i)⁻¹ ^ m) ∧ f ∈ V ∧
    IsModerateGrowthHeckeModule Sg t (V.map (LinearMap.funLeft ℂ ℂ e.symm)) ∧
    (∀ φ ∈ V, IsSmoothAutomorphicModerateGrowth φ ∧ (∀ l, der l φ ∈ V) ∧ ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V) ∧
    ∀ V' ≤ V, f ∈ V' → (∀ φ ∈ V', (∀ g, (fun a => φ (a * g)) ∈ V') ∧ (∀ l, der l φ ∈ V') ∧
      ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V') → V' = V
def zOf (k : Type) [Field k] [NumberField k] {r : ℕ} (l : UnitaryConverseTheorem.Lev r) (sz : Fin l.β.r → ℂ) : Fin l.β.r → ℂ :=
  fun i => sz i / (Fintype.card (Fin (l.m i)) * AutomorphicRepresentationsGL.dK k : ℝ) - l.β.rho i
def InducedEmbedsInLocalComponent : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → Tree → SatakeG →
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
    ∃ Λ : (AutomorphicComparison.GLv (Fin r) v → ⨂[ℂ] i, (AutomorphicRepresentationsGL.reidx (l.e i).toEquiv ((ρ i).loc v)).Y) →ₗ[ℂ] σ'.V,
      (∀ F ∈ l.I ρ (zOf k l sz) v, ∀ h : (lf v).G r, Λ (SymplecticTransfer.rt h F) = σ'.π h (Λ F)) ∧
      ∀ F ∈ l.I ρ (zOf k l sz) v, Λ F = 0 → F = 0
end ArtinGalois.AutomorphicHeckeAnalysis
