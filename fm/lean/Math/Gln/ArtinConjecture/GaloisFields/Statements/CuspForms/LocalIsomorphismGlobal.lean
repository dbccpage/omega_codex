import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.LocalIsomorphismDefs
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
open LocalCorrespondence (lf)
def NearParF : Prop := ∀ (r : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] (f g : RamanujanSelberg.Form F) (h : f.n = g.n)
    (v : RamanujanSelberg.Pl F) (U : LocalCorrespondence.WD (lf v) f.n), Near f g → HasFiniteLocalParameter r v f.φ U → HasFiniteLocalParameter r v g.φ (h ▸ U)
def GlobId : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → Tree → SatakeG →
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
    (∀ i, (zOf k l sz i).re = 0) ∧ ∃ U : ∀ i, LocalCorrespondence.WD (lf v) (l.m i), LocalCorrespondence.WD.IsSum U (fun _ => 0) (rec _ r σ') ∧
      ∀ i (τ : LocalCorrespondence.Irr (lf v) (l.m i)), AutomorphicRepresentationsGL.IsIsomorphicRep (⟨τ.V, τ.π⟩ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (l.m i)) v))
        (((ρ i).loc v).tw (zOf k l sz i)) → LocalCorrespondence.WD.Iso (rec _ _ τ) (U i)
def InducedEmbedsOfGlobalId : Prop := GlobId → ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbedsInLocalComponent
end ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne
